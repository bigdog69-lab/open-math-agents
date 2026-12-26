// Independent exhaustive test of every pair of sorted depth lists.
// Build with c++ -O3 -std=c++17 ExhaustiveNine.cpp -lgmpxx -lgmp -o check9
// Run ./check9. No input, no randomness, no spatial pruning.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
using Q = mpq_class;
constexpr int grid=32, scale=10000, nOther=7;
using Tuple=std::array<int,nOther>;
Q cube(Q x) { return x*x*x; }
Q force(Q x) { Q a=cube(1/(x*x)); return (a-2*a*a)/x; }
int up(Q x) {
  x.canonicalize();
  if (x<0 || x>=2) throw std::logic_error("unexpected entry");
  mpz_class q=(scale*x.get_num()+x.get_den()-1)/x.get_den();
  return q.get_si();
}
struct Bounds {
  int p, any, near[grid], across[grid][grid], same[grid][grid];
  Bounds(Q lower, Q upper) {
    p=-up(2+upper*force(upper))+2*scale;
    any=up(upper/10);
    for (int i=0; i<grid; ++i) {
      Q h=Q(i)/grid, radius2=2*lower*lower*(1+h), w=cube(1/radius2);
      if(w>=Q(1,4)) throw std::logic_error("radius");
      near[i]=up(w*(Q(1,2)-w));
      for (int j=0; j<grid; ++j) {
        Q r=lower*(1+h+Q(j)/grid);
        across[i][j]=r<Q(5,4) ? any : up(upper*force(r));
        same[i][j]=any;
        if (i>=j && i!=grid-1) {
          Q gap=upper*(i-j+1)/grid;
          same[i][j]=std::min(any,up(upper*gap*9/100));
        }
      }
    }
  }
  bool rules_out(const Tuple& left,int nl,const Tuple& right,int nr) const {
    const int middle=nOther-nl-nr;
    // For each cut, sum the contributions edge by edge.
    for(int j=0;j<=nl;++j){
      int rhs=grid*625*middle;
      for (int k=0;k<nr;++k) rhs+=grid*near[right[k]];
      for (int k=0;k<j;++k) rhs+=(left[k]+1)*p;
      for (int k=j;k<nl;++k) {
        rhs+=grid*(near[left[k]]+middle*any);
        for(int m=0;m<nr;++m) rhs+=grid*across[left[k]][right[m]];
        for(int m=0;m<j;++m) rhs+=grid*same[left[k]][left[m]];
      }
      if (rhs<grid*p) return true;
    }
    return false;
  }
};
using Count=std::uint64_t;
Count choose(int n, int k){
  Count c=1;
  for (int i=1;i<=k;++i) c=c*(n-i+1)/i;
  return c;
}
struct Test {
  Tuple a{},b{};
  int l,r;
  Bounds v;
  Count hits=0;
  void point() {
    ++hits;
    if (v.rules_out(a,l,b,r) || v.rules_out(b,r,a,l)) return;
    std::cerr<<"Unresolved:";
    for(int i=0;i<l;++i) std::cerr<<" "<<a[i];
    std::cerr<<" |";
    for(int i=0;i<r;++i) std::cerr<<" "<<b[i];
    std::cerr<<std::endl;
    throw std::logic_error("counterexample to exclusion");
  }
  void enumerate(int j) {
    if (j==l+r) { point(); return; }
    auto& t=j<l ? a : b;
    int pos=j<l ? j : j-l;
    for(int k=pos ? t[pos-1] : 0;k<grid;++k) {
      t[pos]=k;
      enumerate(j+1);
    }
  }
  Count run() {
    Count total=0;
    for(l=0;2*l<=nOther;++l) for(r=l;r+l<=nOther;++r) {
      hits=0;
      enumerate(0);
      if (hits!=choose(grid+l-1,l)*choose(grid+r-1,r))
        throw std::logic_error("enumeration count");
      std::cout<<l<<" "<<r<<" "<<nOther-l-r<<" "<<hits<<std::endl;
      total+=hits;
    }
    return total;
  }
};
int main(){
  Test first{{},{},0,0,Bounds(Q(97,100),Q(99,100))};
  Test second{{},{},0,0,Bounds(Q(99,100),Q(1001,1000))};
  Count a=first.run(), b=second.run();
  std::cout<<"OK. First interval "<<a<<", second "<<b<<", total "<<a+b<<std::endl;
}
