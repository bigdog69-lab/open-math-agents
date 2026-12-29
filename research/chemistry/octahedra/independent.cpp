// Independent verifier. C++20 with GMP. Run without -DNDEBUG.
// No floating point operations and no solver input beyond the integer table.
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <vector>
#include <string>
#include <utility>
using namespace std;
using Z = mpz_class;
using Rat = mpq_class;
using Point = array<int,3>;
using Mat = vector<vector<Z>>;
using Box = vector<long>;
static_assert(sizeof(long) >= 8);
map<Point,long> table;
int width = 0;
long calls = 0;
int deepest = 0;
Z C(int n, int k) {
    Z val;
    mpz_bin_uiui(val.get_mpz_t(), n, k);
    return val;
}
Z power(Z x, int k) {
    Z a;
    mpz_pow_ui(a.get_mpz_t(),x.get_mpz_t(),k);
    return a;
}
long coeff(int x,int y,int z) {
    Point p = {abs(x),abs(y),abs(z)};
    sort(p.rbegin(),p.rend());
    auto it=table.find(p);
    return it==table.end()?0:it->second;
}
void input(const string &filename) {
    ifstream f(filename);
    assert(f.good());
    int a,b,c;
    long w;
    while(f >> a) {
        f >> b >> c >> w;
        assert(!f.fail() && a <= 45 && a >= b && b >= c && c >= 0);
        auto t = table.emplace(Point{a,b,c},w);
        assert(t.second);
        width = max(width,a);
    }
    assert(f.eof() && width > 0);
    Z sum=0, value=0;
    for(int i=-width;i<=width;i++) for(int j=-width;j<=width;j++)
        for(int k=-width;k<=width;k++) {
            long a=coeff(i,j,k);
            sum += a;
            if(max({abs(i),abs(j),abs(k)}) <= 1)
                value += Z(a)*(i?1:4)*(j?1:4)*(k?1:4);
        }
    assert(value>0 && sum>0);
    Rat bound(9*value,2*sum);
    bound.canonicalize();
    cout << "Integral " << sum << ", 216 times f(0) " << value << endl;
    cout << "Bound " << bound << endl;
}
// Check on the entire cube, bisecting one coordinate at a time.
// After bisection translate the first coordinate to last place.
void certify(Box &b,int n,int level) {
    calls++;
    deepest = max(deepest,level);
    if(*min_element(b.begin(),b.end())>=0) return;
    if(level>=100 || b[0]<0) {
        cerr<<"Failed at depth "<<level<<", lower coefficient "<<b[0]<<endl;
        exit(1);
    }
    Box left(b.size()),right(b.size());
    const int nn=n*n;
    for(int t=0;t<n;t++) {
        int last=(n-1-t)*nn;
        for(int i=0;i<nn;i++) {
            left[i*n+t]=b[i];
            right[i*n+(n-1-t)]=b[last+i];
        }
        // C++20 specifies rounding towards negative infinity for signed >>.
        for(int i=0;i<last;i++) b[i]=(b[i]+b[i+nn])>>1;
    }
    certify(left,n,level+1);
    certify(right,n,level+1);
}
void apply_check(const Mat &M, const Z &scale, vector<Z> u, Z divisor) {
    int n=M.size();
    assert(int(u.size())==n*n*n && scale>0 && divisor>0);
    for(int axis=0;axis<3;axis++) {
        vector<Z> v(u.size());
        for(int i=0;i<n*n;i++) for(int k=0;k<n;k++) {
            if(u[k*n*n+i]==0) continue;
            for(int j=0;j<n;j++) v[i*n+j] += M[j][k]*u[k*n*n+i];
        }
        u.swap(v);
        divisor *= scale;
    }
    Z vmax=0;
    for(const Z &z:u) if(abs(z)>vmax) vmax=abs(z);
    while(vmax >= (divisor<<61)) divisor *= 2;
    Box box(u.size());
    for(size_t i=0;i<u.size();i++) {
        Z s;
        mpz_fdiv_q(s.get_mpz_t(),u[i].get_mpz_t(),divisor.get_mpz_t());
        assert(s.fits_slong_p());
        box[i]=s.get_si();
    }
    certify(box,n,0);
}
void spectrum() {
    int d=width, n=d+1;
    Z scale=1;
    for(int k=0;k<=d;k++)
        scale=lcm(scale,C(d,k));
    // Power coefficients of T_j(2u-1) by the three-term recurrence.
    Mat P(n,vector<Z>(n)),B=P;
    P[0][0]=1;
    P[1][0]=-1;
    P[1][1]=2;
    for(int j=2;j<=d;j++) for(int k=0;k<=j;k++) {
        P[j][k]=-2*P[j-1][k]-P[j-2][k];
        if(k) P[j][k]+=4*P[j-1][k-1];
    }
    for(int i=0;i<=d;i++) for(int j=0;j<=d;j++) for(int k=0;k<=i;k++)
        B[i][j]+=P[j][k]*C(i,k)*(scale/C(d,k));
    vector<Z> p(n*n*n);
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) for(int k=0;k<n;k++)
        p[(i*n+j)*n+k]=Z(coeff(i,j,k))*(i?2:1)*(j?2:1)*(k?2:1);
    calls=deepest=0;
    apply_check(B,scale,p,1);
    cout<<"Fourier OK, visited "<<calls<<" boxes, depth "<<deepest<<endl;
}
// Invert the tensor interpolation rule at 0,1/d,...,1.
pair<Mat,Z> interpolate(int d) {
    int n=d+1;
    vector<vector<Rat>> M(n,vector<Rat>(2*n));
    for(int i=0;i<n;i++) {
        M[i][i+n]=1;
        for(int j=0;j<n;j++)
            M[i][j]=Rat(C(d,j)*power(i,j)*power(d-i,d-j),power(d,d));
        for(Rat &r:M[i]) r.canonicalize();
    }
    for(int i=0;i<n;i++) {
        Rat a=M[i][i];
        assert(a!=0);
        for(Rat &v:M[i]) v/=a;
        for(int j=0;j<n;j++) if(i!=j) {
            Rat b=M[j][i];
            for(int k=0;k<2*n;k++) M[j][k]-=b*M[i][k];
        }
    }
    Z scale=1;
    for(const auto &row:M) for(const Rat &v:row) scale=lcm(scale,v.get_den());
    Mat ans(n,vector<Z>(n));
    for(int i=0;i<n;i++) for(int j=0;j<n;j++) {
        assert(M[i][j]==(i==j?1:0));
        Rat v=M[i][n+j]*scale;
        assert(v.get_den()==1);
        ans[i][j]=v.get_num();
    }
    return {ans,scale};
}
// B3(t/D) times 6 D^3, using positive parts.
long spline(long t,long D) {
    auto cube=[](long a)->long {return a>0?a*a*a:0;};
    if(t<=-2*D || t>=2*D) return 0;
    long value=cube(t+2*D)-4*cube(t+D)+6*cube(t)-4*cube(t-D);
    assert(value>=0 && value<=4*D*D*D);
    return value;
}
using Coeff = array<array<array<long,4>,4>,4>;
Z at_point(const Coeff &q,Point loc,int D) {
    long b[3][4];
    for(int l=0;l<3;l++) {
        assert(0<=loc[l] && loc[l]<=D);
        for(int i=0;i<4;i++) b[l][i]=spline(loc[l]-(i-1)*D,D);
    }
    Z v=0;
    for(int i=0;i<4;i++) if(b[0][i])
        for(int j=0;j<4;j++) if(b[1][j]) {
            Z p=0;
            for(int k=0;k<4;k++) p+=Z(q[i][j][k])*b[2][k];
            v-=p*b[0][i]*b[1][j];
        }
    return v;
}
void space() {
    const auto full=interpolate(3), cut=interpolate(9);
    calls=deepest=0;
    int cells=0, tested=0, simplices=0;
    for(int i=0;i<=width+1;i++) for(int j=0;j<=i;j++) for(int k=0;k<=j;k++) {
        int need=18-i-j-k;
        if(need>=3) continue;
        cells++;
        Coeff q;
        bool positive=false;
        for(int x=0;x<4;x++) for(int y=0;y<4;y++) for(int z=0;z<4;z++) {
            auto a=coeff(i+x-1,j+y-1,k+z-1);
            q[x][y][z]=a;
            if(a>0) positive=true;
        }
        if(!positive) continue;
        tested++;
        if(need<=0) {
            vector<Z> u;
            for(int a=0;a<=3;a++) for(int b=0;b<=3;b++) for(int c=0;c<=3;c++)
                u.push_back(at_point(q,{a,b,c},3));
            apply_check(full.first,full.second,u,power(3,9));
            continue;
        }
        // Rank the fractional parts of x, x+y and x+y+z in the unit cell.
        // Every descent in rank contributes 1 to the integer part of x+y+z.
        Point order={0,1,2};
        int count=0;
        do {
            int g=(order[0]>order[1]), h=(order[1]>order[2]);
            if(g+h<need) continue;
            count++; simplices++;
            vector<Z> u;
            const int D=729;
            for(int a=0;a<=9;a++) for(int b=0;b<=9;b++) for(int c=0;c<=9;c++) {
                Point seq = {a*b*c,9*a*b,81*a};
                int x=seq[order[0]], y=seq[order[1]], z=seq[order[2]];
                u.push_back(at_point(q,{x,y-x+D*g,z-y+D*h},D));
            }
            apply_check(cut.first,cut.second,u,power(D,9));
        } while(next_permutation(order.begin(),order.end()));
        assert(count==(need==2?1:5));
    }
    cout<<"Physical OK, "<<cells<<" cells, "<<tested<<" with positive entries, "
        <<simplices<<" simplices. Visited "<<calls<<" boxes, depth "<<deepest<<endl;
}
int main(int argc, char **argv) {
    assert(argc==2);
    input(argv[1]);
    space();
    spectrum();
    cout<<"Exact checks passed"<<endl;
}
