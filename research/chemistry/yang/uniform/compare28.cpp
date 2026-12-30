#include "lower.cpp"
#ifndef __AVX512IFMA__
#error Compile this comparison with -mavx512ifma on a supporting CPU
#endif
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <random>

#include <cassert>
#include <iostream>
int main() {
  using namespace std;
  mt19937_64 z(963017);
  const int n=2048;
  vector<i64> a(n),b(n),c(n),d(n);
  i64 low=i64(unit)-1, high=(1LL<<30)-1;
  long checked=0;
  auto test=[&](int l){
    for(int j=0;j<4;j++) {
      I p=dot(l,a.data()+j,b.data()+j,c.data()+j,d.data()+j);
      I q=exact_dot(l,a.data()+j,b.data()+j,c.data()+j,d.data()+j);
      assert(p==q); checked++;
      if(l+j+1>n)break;
    }
  };
  for(int bit=0;bit<36;bit++){
    for(int i=0;i<n;i++){
      a[i]=(bit%3-1)*high;
      b[i]=((bit/3)%2)*low;
      c[i]=((bit/6)%3-1)*high;
      d[i]=((bit/18)%2)*low;
    }
    for(int l:{1,5,8,12,48,1024,1999,2047,2048})test(l);
  }
  for(int r=0;r<25;r++){
    for(int i=0;i<n;i++){
      a[i]=i64(z()%(high*2+1))-high;
      b[i]=z()&low;
      c[i]=i64(z()%(high*2+1))-high;
      d[i]=z()&low;
    }
    for(int l=1;l<=n;l++)test(l);
  }
  assert(checked==205766);
  std::cout<<"PASS "<<checked<<" scalar and IFMA dot products"<<std::endl;
}
