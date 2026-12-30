// Optional accelerator for exact lower bounds on polynomial Gram matrices.
// This file uses signed 128-bit integers. A negative return code indicates
// an unsupported input. Floating-point arrays are suggestions only.
#include <cstdint>
#include <cstring>
#include <cmath>
#include <algorithm>
#include <vector>
#include <limits>
using I = __int128_t;
using i64 = std::int64_t;
using u64 = std::uint64_t;
static_assert(sizeof(I)==16 && sizeof(double)==8 && sizeof(i64)==8);
static constexpr I one=I(1);
static constexpr I unit=one<<52;
static inline I mag(I x) { return x<0 ? -x : x; }
static inline I get(const unsigned char *s) {
  // The Python driver checks that the host is little endian.
  I x;
  std::memcpy(&x,s,16);
  return x;
}
static inline void put(unsigned char *s, I x) {
  std::memcpy(s,&x,16);
}
static inline bool valid(I x) {
  return -(one<<117)<x && x<(one<<117);
}

// C has k+1 rows, each a packed upper triangle of p elements.
// Truncation toward zero costs less than one fixed-point unit at each
// averaging level. Each output differs from the corresponding exact
// Bernstein coefficient by at most k plus the previous error.
extern "C" int halve(int k,int p,unsigned char *C,unsigned char *R) {
  if(k<1 || k>96 || p<1 || p>2100000)return -1;
  std::size_t stride=16*std::size_t(p);
  for(int j=0;j<p;++j) {
    I a[97];
    for(int i=0;i<=k;++i) {
      a[i]=get(C+16*j+i*stride);
      if(!valid(a[i]))return -2;
    }
    for(int r=0;r<=k;++r) {
      put(C+16*j+r*stride,a[0]);
      put(R+16*j+(k-r)*stride,a[k-r]);
      for(int i=0;i<k-r;++i)a[i]=(a[i]+a[i+1])/2;
    }
  }
  return 0;
}

extern "C" int matrix(int n,const unsigned char *C,double *G) {
  if(n<1 || n>2048)return -1;
  for(int i=0;i<n;++i)for(int j=i;j<n;++j) {
    I x=get(C);
    if(!valid(x))return -2;
    C+=16;
    G[i*n+j]=G[j*n+i]=std::ldexp(double(x),-80);
  }
  return 0;
}

// H is lower triangular with H_ij = (a_ij 2^52 + b_ij) / 2^66.
// The entries above the diagonal are implicitly zero. With n<=2^11,
// |a| < 2^30 and |b| < 2^53, the absolute sums for the three terms
// below are bounded by 2^71, 2^95 and 2^117, respectively. Multiplying
// the first by 2^52 still gives less than 2^123. The returned integer
// is within one unit of 2^80 times the dot product.
static inline I dot(int count,const i64 *a,const i64 *b,const i64 *c,const i64 *d) {
  I x=0,y=0,z=0;
  for(int i=0;i<count;++i) {
    x+=I(a[i])*c[i];
    y+=I(a[i])*d[i]+I(b[i])*c[i];
    z+=I(b[i])*d[i];
  }
  return x*unit+y+z/unit;
}

// Optional SIMD implementation of exactly the same dot product.
// Compile with -mavx512ifma for a CPU with AVX-512 IFMA, or omit
// that flag for the portable version. The normalized low limbs satisfy
// 0 <= b,d < 2^52. Shift the high limbs a,c by h = 2^30 so that all
// products have unsigned operands of at most 52 bits. After summation,
// subtract h sum(a+c+h) for the first term, h sum(b+d) for the second.
// A product is split exactly after bit 52. Every aggregate of high or
// low limbs contains at most 2*2048 terms, each strictly below 2^52,
// hence it fits in an unsigned 64-bit word. We use no saturating sums.
// The correction terms and shifted dot products fit in signed 128 bits.
#if defined(__AVX512IFMA__) && !defined(SCALAR_ONLY)
#include <immintrin.h>
static inline u64 sum8(__m512i v) {
  u64 w[8]; std::memcpy(w,&v,64);
  u64 r=0;
  for (u64 q:w) r+=q;
  return r;
}
static inline I exact_dot(int count,const i64 *a,const i64 *b,const i64 *c,const i64 *d) {
  const I h=one<<30;
  const __m512i p=_mm512_set1_epi64(1LL<<30),zero=_mm512_setzero_si512();
  __m512i x0=zero,x1=zero,y0=zero,y1=zero,z0=zero,z1=zero,s=zero,t=zero;
  int i=0;
  for(;i+8<=count;i+=8) {
    __m512i A=_mm512_add_epi64(_mm512_loadu_si512(a+i),p);
    __m512i C=_mm512_add_epi64(_mm512_loadu_si512(c+i),p);
    __m512i B=_mm512_loadu_si512(b+i);
    __m512i D=_mm512_loadu_si512(d+i);
    s=_mm512_add_epi64(s,_mm512_add_epi64(A,C));
    t=_mm512_add_epi64(t,_mm512_add_epi64(B,D));
    x0=_mm512_madd52lo_epu64(x0,A,C);
    x1=_mm512_madd52hi_epu64(x1,A,C);
    y0=_mm512_madd52lo_epu64(y0,A,D);
    y1=_mm512_madd52hi_epu64(y1,A,D);
    y0=_mm512_madd52lo_epu64(y0,B,C);
    y1=_mm512_madd52hi_epu64(y1,B,C);
    z0=_mm512_madd52lo_epu64(z0,B,D);
    z1=_mm512_madd52hi_epu64(z1,B,D);
  }
  I x=I(sum8(x1))*unit+sum8(x0)-h*(I(sum8(s))-h*i);
  I y=I(sum8(y1))*unit+sum8(y0)-h*sum8(t);
  I z=I(sum8(z1))*unit+sum8(z0);
  for(;i<count;++i) {
    x+=I(a[i])*c[i];
    y+=I(a[i])*d[i]+I(b[i])*c[i];
    z+=I(b[i])*d[i];
  }
  return x*unit+y+z/unit;
}
#else
static inline I exact_dot(int count,const i64 *a,const i64 *b,const i64 *c,const i64 *d) {
  return dot(count,a,b,c,d);
}
#endif

// C/2^80 approximates a symmetric Bernstein control of the rounded Gram
// polynomial with entrywise error at most (1 + depth*degree) / 2^80.
// Subtract H H^t and check diagonal dominance at (9/8 * 2^-level)^2.
// The only successful return is 1. E is a floating-point residual at
// a different shift, used exclusively to suggest the next candidate.
extern "C" int certify(int n,int level,int degree,int depth,int r,
     const unsigned char *C,const i64 *a,const i64 *b,double *E) {
  if(n<1 || n>2048 || level<0 || level>36 || degree<1 || degree>96 ||
      depth<0 || depth>12 || r<9 || r>20)return -1;
  for(int i=0;i<n*n;++i) {
    if(mag(I(a[i]))>=(one<<30) || b[i]<0 || b[i]>=(one<<52))return -2;
  }
  const I u=one<<(74-2*level);
  const I shift=81*u, guess=r*r*u;
  const I budget=I(n)*(2+depth*degree);
  // |entry| < 2^124. Capping an off-diagonal sum here can only
  // produce a failure since every diagonal is strictly smaller.
  const I cap=one<<124;
  std::vector<I> diag(n),radius(n);
  for(int i=0;i<n;++i)for(int j=i;j<n;++j) {
    I x=get(C);
    if(!valid(x))return -3;
    C+=16;
    I d=x-exact_dot(i+1,a+i*n,b+i*n,a+j*n,b+j*n);
    if(i==j) {
      diag[i]=d;
      d-=guess;
    } else {
      radius[i]=std::min(cap,radius[i]+mag(d));
      radius[j]=std::min(cap,radius[j]+mag(d));
    }
    E[i*n+j]=E[j*n+i]=std::ldexp(double(d),-80);
  }
  for(int i=0;i<n;++i)
    if(diag[i]<=shift+radius[i]+budget)return 0;
  return 1;
}

// A low-cost sufficient test with H = 0, useful for very small margins.
extern "C" int direct(int n,int level,int degree,int depth,const unsigned char *C) {
  if(n<1 || n>2048 || level<0 || level>36 || degree<1 || degree>96 ||
      depth<0 || depth>12)return -1;
  const I margin=81*(one<<(74-2*level))+I(n)*(2+degree*depth);
  std::vector<I> radius(n);
  for(int i=0;i<n;++i) {
    const I d=get(C);
    C+=16;
    if(!valid(d))return -2;
    for(int j=i+1;j<n;++j) {
      const I x=get(C);
      C+=16;
      if(!valid(x))return -2;
      if(mag(x)>=(one<<115))return 0;
      radius[i]+=mag(x);
      radius[j]+=mag(x);
    }
    if(d<=margin+radius[i])return 0;
  }
  return 1;
}
