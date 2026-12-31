// Optional acceleration for exact integer-polynomial leading minors.
// C++17, GMP.  Python checks all dimensions, primes and roots of unity.
// The pure-Python front end also offers a standalone Bareiss calculation.
#include <algorithm>
#include <cstdint>
#include <vector>
#include <gmpxx.h>

using U = uint32_t;
using W = uint64_t;
using Vec = std::vector<U>;

// Arithmetic modulo a prime p < 2^30.
struct Field {
    const U p;
    const W reciprocal;
    explicit Field(U prime):p(prime),reciprocal(UINT64_MAX/p) {}
    U red(W x) const {
        W q=(__uint128_t(x)*reciprocal)>>64;
        W r=x-q*p;
        return U(r>=p ? r-p : r);
    }
    U mul(U a, U b) const {return red(W(a)*b);}
    U add(U a, U b) const {return a+b>=p ? a+b-p : a+b;}
    U sub(U a, U b) const {return a>=b ? a-b : a+p-b;}
    U pow(U a, U k) const {
        U x=1;
        while (k) {
            if (k&1) x=mul(x,a);
            k>>=1; a=mul(a,a);
        }
        return x;
    }
    U inv(U a) const {return pow(a,p-2);}

    // At the powers of w in natural order. Inverse uses 1/w, then 1/n.
    void transform(U *a, int n, const Vec &roots) const {
        for(int i=1,j=0;i<n;++i) {
            int k=n/2;
            for(;j&k;k>>=1) j^=k;
            j^=k;
            if(i<j) std::swap(a[i],a[j]);
        }
        for (int b=1;b<n;b*=2) {
            for(int j=0;j<n;j+=2*b)
                for(int k=0;k<b;++k) {
                    U x=a[j+k], y=mul(a[j+k+b],roots[k*(n/(2*b))]);
                    a[j+k]=add(x,y);
                    a[j+k+b]=sub(x,y);
                }
        }
    }

    // Compute det(x[:m,:m]) using pivoting. Used only for a zero pivot.
    U determinant(const Vec &x, int n, int m) const {
        U v=1;
        Vec a=x;
        for(int i=0;i<m;++i) {
            int j=i;
            while(j<m && !a[j*n+i]) ++j;
            if(j==m) return 0;
            if(j!=i) {
                v=sub(0,v);
                for(int k=i;k<m;++k) std::swap(a[i*n+k],a[j*n+k]);
            }
            U t=a[i*n+i];
            v=mul(v,t);
            U d=inv(t);
            for(int h=i+1;h<m;++h) if(a[h*n+i]) {
                U c=mul(d,a[h*n+i]);
                for(int k=i+1;k<m;++k)
                    a[h*n+k]=sub(a[h*n+k],mul(c,a[i*n+k]));
            }
        }
        return v;
    }

    void leading(const Vec &x, int n, U *out, int step) const {
        Vec a=x;
        U v=1;
        for(int i=0;i<n;++i) {
            U t=a[i*n+i];
            v=mul(v,t);
            out[i*step]=v;
            if(i+1==n) break;
            if(!t) {
                for(int m=i+2;m<=n;++m)
                    out[(m-1)*step]=determinant(x,n,m);
                break;
            }
            U d=inv(t);
            for(int h=i+1;h<n;++h) if(a[h*n+i]) {
                U c=mul(d,a[h*n+i]);
                for(int k=i+1;k<n;++k)
                    a[h*n+k]=sub(a[h*n+k],mul(c,a[i*n+k]));
            }
        }
    }
};

// input is n*n polynomials, each s entries long. m is a power of two
// exceeding the degree of every leading minor. Result: n*m decimal
// strings of stride bytes each. Caller supplies enough space.
extern "C" int minors(const int64_t *input,int n,int s,int m,int count,
                      const U *primes,const U *omega,char *out,int stride) {
    if(n<1||s<1||m<s||count<1||stride<4) return 1;
    std::vector<mpz_class> accum(n*m);
    mpz_class modulus=1;
    Vec roots(m),invroots(m),a(n*n*m),x(n*n),det(n*m);
    try {
        for (int h=0;h<count;++h) {
            const Field f(primes[h]);
            if(f.p>=(1u<<30)||!omega[h])return 2;
            roots[0]=invroots[0]=1;
            for(int k=1;k<m;++k)invroots[m-k]=roots[k]=f.mul(roots[k-1],omega[h]);
            for(int j=0;j<n*n;++j) {
                U *v=&a[m*j];
                bool constant=true;
                for(int i=0;i<s;++i) {
                    int64_t y=input[s*j+i]%int64_t(f.p);
                    v[i]=U(y<0?y+f.p:y);
                    if(i&&v[i])constant=false;
                }
                if(constant) std::fill(v+1,v+m,v[0]);
                else {
                    std::fill(v+s,v+m,0);
                    f.transform(v,m,roots);
                }
            }
            for(int i=0;i<m;++i) {
                for(int j=0;j<n*n;++j)x[j]=a[j*m+i];
                f.leading(x,n,det.data()+i,m);
            }
            for(int j=0;j<n;++j) f.transform(det.data()+j*m,m,invroots);
            U inverse_length=f.inv(m);
            U inverse_base=f.inv(U(mpz_fdiv_ui(modulus.get_mpz_t(),f.p)));
            for(int i=0;i<n*m;++i) {
                U want=f.mul(det[i],inverse_length);
                U have=U(mpz_fdiv_ui(accum[i].get_mpz_t(),f.p));
                U digit=f.mul(f.sub(want,have),inverse_base);
                if(digit)mpz_addmul_ui(accum[i].get_mpz_t(),modulus.get_mpz_t(),digit);
            }
            modulus*=f.p;
        }
        for(int j=0;j<n*m;++j) {
            if(2*accum[j]>modulus)accum[j]-=modulus;
            if(mpz_sizeinbase(accum[j].get_mpz_t(),10)+2>size_t(stride))return 3;
            mpz_get_str(out+j*stride,10,accum[j].get_mpz_t());
        }
    } catch(...) {return 4;}
    return 0;
}
