// Independent CS16 verification by power series with a scalar majorant.
// Build with g++ -O3 -std=c++17 majorant.cpp -lgmpxx -lgmp
// Standard input is the plain integer table from table.py.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <vector>

using Z = mpz_class;
using P = std::array<Z,3>;
using Linear = std::array<P,3>;
using Set = std::vector<P>;

constexpr int n = 32;
const Z S("1000000000000000000000000000000");
const Z S2 = S*S;
const Z inputScale("1000000000000000000");
Z power(Z a, unsigned i) {
    Z b;
    mpz_pow_ui(b.get_mpz_t(),a.get_mpz_t(),i);
    return b;
}
const Z tailPower = power(6,n+1);
Z ceildiv(Z a, Z b) { return (a+b-1)/b; }
void require(bool ok) {
    if (!ok) throw std::runtime_error("certificate rejected");
}
Z mag(const P& v) {
    Z a=abs(v[0]), b=abs(v[1]), c=abs(v[2]);
    return std::max(a,std::max(b,c));
}
P radii(const Set& W) {
    P r{};
    for (auto& v:W) for (int i=0;i<3;++i) r[i]+=abs(v[i]);
    return r;
}

// A real scalar and the three components of its gradient.
struct Jet {
    Z value;
    P grad;
};
void addProduct(Jet& out, const Jet& a, const Jet& b) {
    out.value += a.value*b.value;
    for(int i=0;i<3;++i) {
        out.grad[i] += a.value*b.grad[i]+a.grad[i]*b.value;
    }
}
Jet next(const Z& h, int order, const Jet& a, const Jet& b, const Jet& e, long sign) {
    Jet t;
    const Z d = S2*order;
    t.value = (a.value-b.value+sign*S*e.value)*h/d;
    for (int i=0;i<3;++i)
        t.grad[i]=(a.grad[i]-b.grad[i]+sign*S*e.grad[i])*h/d;
    return t;
}

struct Step {
    P point;
    Linear A;
    Z tube, error;
};
// The scalar majorant starts at M+r. Its ratio 3 h (M+r) is <= 1/6.
Step estimate(const P& p, Z h, Z r) {
    Z M = std::max(S,mag(p));
    require(h>0 && 24*h*M<=S2 && 3*r<S && 18*h*(M+r)<=S2);
    std::array<Jet,n+1> x{},y{},z{};
    x[0].value=p[0]; y[0].value=p[1]; z[0].value=p[2];
    x[0].grad[0]=y[0].grad[1]=z[0].grad[2]=S;
    Step v{};
    v.point = p;
    for (int i=0;i<3;++i) v.A[i][i]=S;
    v.tube = r;
    for (int k=1;k<=n;++k) {
        Jet xy{},yz{},c{},zero{};
        for (int j=0;j<k;++j) {
            addProduct(xy,x[j],y[k-1-j]);
            addProduct(yz,y[j],z[k-1-j]);
        }
        if (k==1) c.value=7*(S/25);
        x[k]=next(h,k,yz,xy,c,1);
        y[k]=next(h,k,xy,zero,y[k-1],-1);
        z[k]=next(h,k,zero,yz,z[k-1],1);
        Z dev = 0;
        int row=0;
        for(const Jet *j:{&x[k],&y[k],&z[k]}) {
            v.point[row]+=j->value;
            Z bound=abs(j->value)*S;
            for(int i=0;i<3;++i) {
                v.A[row][i]+=j->grad[i];
                bound+=abs(j->grad[i])*r;
            }
            dev=std::max(dev,bound);
            ++row;
        }
        v.tube+=ceildiv(dev,S);
    }
    v.error=16*(n+1)+ceildiv(2*(M+r),tailPower)+ceildiv(6*h*r*r,S2);
    v.tube+=v.error;
    return v;
}

void applyStep(const Step& a, Set& W) {
    for(auto& w: W) {
        P u;
        for(int i=0;i<3;++i)
            u[i]=(a.A[i][0]*w[0]+a.A[i][1]*w[1]+a.A[i][2]*w[2])/S;
        w=std::move(u);
    }
    // w is measured in units of 1/S, one truncation per old generator.
    Z r=a.error+W.size();
    W.push_back({r,0,0});
    W.push_back({0,r,0});
    W.push_back({0,0,r});
}

struct Box { Z x,z,u,w,v,t; };
struct Image {
    P p;
    Set W;
    Z eta,q;
    unsigned steps;
};

Image integrate(const Box& b) {
    Z remaining=b.t;
    P p={b.x,S,b.z};
    Set W={{b.u,0,b.w},{b.v,0,0}};
    unsigned steps=0;
    std::vector<int> signs;
    Z h=0;
    while (remaining>0) {
        ++steps;
        Z limit=S2/(24*std::max(S,mag(p)));
        h=std::min(remaining,limit);
        if (h<remaining && remaining<2*h) h=remaining/2;
        Step a;
        for (;;) {
            require(h>S/10000000 && steps<=10000);
            a=estimate(p,h,mag(radii(W)));
            if (abs(p[1]-S)>a.tube) break;
            if (abs(p[0]-S)>a.tube) {
                int s=(p[0]>S ? 1 : -1);
                if (signs.empty() || signs.back()!=s) signs.push_back(s);
                break;
            }
            h/=2;
        }
        if (remaining==h) require(p[0]+a.tube<S);
        applyStep(a,W);
        p=a.point;
        remaining-=h;
    }
    require(signs==std::vector<int>{-1,1,-1});
    P r=radii(W);
    r[1]+=abs(p[1]-S);
    Z eta=3*r[1]+1;
    Z q=mag(r)+2*eta;
    require(q<S/100 && eta<h && 2*p[0]<S && p[0]>0 && p[2]>0 && 4*p[2]<S);
    require(b.t-eta>8*S && b.t+eta<17*S);
    return {p,std::move(W),eta,q,steps};
}

void test(const Image& a, const Box& b) {
    const auto& p=a.p;
    // Direct estimate of the exit coordinate on both faces.
    Z e=abs(a.W[0][2])-abs(p[2]-b.z);
    for (size_t i=1;i<a.W.size();++i) e-=abs(a.W[i][2]);
    Z dz=ceildiv(a.eta*a.q*(p[2]+a.q),S2);
    require(e-dz>b.w);

    // Evaluate a linear form whose derivative almost vanishes at arrival.
    Z beta=b.w*(p[0]-p[2]-7*(S/25))/(S-p[0]);
    Z h=abs(b.w*(p[0]-b.x)-b.u*(p[2]-b.z)-beta*(p[1]-S));
    for (auto& w:a.W) h+=abs(b.w*w[0]-b.u*w[2]-beta*w[1]);
    Z change=ceildiv(a.eta*(S+3*a.q*(b.w+abs(b.u)+abs(beta))),S);
    require(h+change<b.w*b.v);
    std::cout<<"  reach >= "<<(1000000*(e-dz)/b.w)
             <<" ppm, height <= "<<ceildiv(1000000*(h+change),b.w*b.v)<<" ppm";
}

// Degree 15 is odd. The Taylor remainder for exp(-x) is positive for x>0.
mpq_class lower(mpq_class time) {
    mpq_class x=mpq_class(689,100000)*time;
    mpq_class m=1, sum=1;
    for (int k=1;k<=15;++k) {
        m*= -x;
        m/= k;
        sum+=m;
    }
    return sum;
}

// N boxes, listed in the long cycle's reverse order starting with the branch.
int main() try {
    int N;
    require(bool(std::cin>>N) && 2<=N && N<=100 && S%inputScale==0);
    std::vector<Box> boxes(N);
    for (int i=0;i<N;++i) {
        Box& b=boxes[i];
        for (Z* t:{&b.x,&b.z,&b.u,&b.w,&b.v,&b.t}) {
            require(bool(std::cin>>*t));
            *t*=S/inputScale;
        }
        require(b.v>0 && b.w>0 && b.x>abs(b.u)+b.v && b.z>b.w);
        require(2*(b.x+abs(b.u)+b.v)<S && b.t<17*S && b.t>8*S);
        for(int j=0;j<i;++j) require(abs(b.z-boxes[j].z)>b.w+boxes[j].w);
    }
    std::string extra;
    require(!(std::cin>>extra) && std::cin.eof());
    Z total=0;
    unsigned steps=0;
    for (int i=0;i<N;++i) {
        Image a=integrate(boxes[i]);
        steps+=a.steps;
        int j=(i+N-1)%N;
        std::cout<<i<<" -> "<<j;
        test(a,boxes[j]);
        std::cout<<std::endl;
        if (i==0) {
            std::cout<<"0 -> 0";
            test(a,boxes[0]);
            std::cout<<std::endl;
            require(100*(boxes[0].t+a.eta)<1251*S);
        }
        total+=boxes[i].t+a.eta;
    }
    require(2*total<723*S);
    require(lower(mpq_class(1251,100))+lower(mpq_class(723,2)) > mpq_class(50013,50000));
    std::cout<<"PASS. "<<N+1<<" coverings, "<<steps<<" steps. Full circuit <= "
             <<ceildiv(1000000*total,S)<<"/1000000."<<std::endl;
} catch (const std::exception& err) {
    std::cerr << err.what() << std::endl;
    return 1;
}
