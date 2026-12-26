// Recompute every meridian inequality from the certified tables supplied by
// independent.py. C++20 makes right shifts of signed integers floor divisions.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using I=std::int64_t;
using Wide=__int128_t;
using std::min;
using std::max;
constexpr I U=I(1)<<21, S=U*U, A=8192, G=16384;
constexpr I RC=13*U/4, CUTOFF=RC*RC, T=9*U/64;
static_assert(S==(I(1)<<42));
I sq(I a){return a*a;}
I low(Wide num){return I(num>>42);}
I high(Wide num){return -low(-num);}
I midLow(I a,I b){return low(Wide(a)*b);}
I midHigh(I a,I b){return high(Wide(a)*b);}
I root(I n) {
    I j=I(std::sqrt(double(n)));
    while(j*j>n)--j;
    while((j+1)*(j+1)<=n)++j;
    return j;
}
struct Range { I l,u; };
Range square(I x,I y){
    return {x<=0&&y>=0?0:min(sq(x),sq(y)),max(sq(x),sq(y))};
}
Range operator+(Range x,Range y){return {x.l+y.l,x.u+y.u};}
Range operator-(Range x,Range y){return {x.l-y.u,x.u-y.l};}
Range operator*(I c,Range y){
    if(c<0) return {c*y.u,c*y.l};
    return {c*y.l,c*y.u};
}
Range operator*(Range a,Range b){
    if(a.l>=0&&b.l>=0)return {midLow(a.l,b.l),midHigh(a.u,b.u)};
    Wide p=Wide(a.l)*b.l, q=Wide(a.l)*b.u, r=Wide(a.u)*b.l, t=Wide(a.u)*b.u;
    return {low(min(min(p,q),min(r,t))),high(max(max(p,q),max(r,t)))};
}
Range reciprocal(Range y){
    if(y.l<=0||y.u<y.l)throw std::logic_error("bad radius");
    return {I(Wide(S)*S/y.u),I((Wide(S)*S+y.l-1)/y.l)};
}
Range cube(Range x){return x*(x*x);}
struct Circle { I h,z,w; };
struct Table { I value,gradient; };
Table angles[2*A+1];
I lowerTail[5*G];
Range q,L,J;
std::uint64_t seen=0,discard=0,proven=0;
int maxDepth=0;

// For m/b between 0 and 2 bound b times the convex integral J(m/b)
// by one derivative at each end of a small parameter interval.
// v and b and the result are all in units 1/(12*S).
template<bool upper> I hinge(I m,I b){
    if(m<=0) return 0;
    if(m>=2*b) return m-b;
    I j=m*A/b, r=m*A-j*b;
    Wide num=Wide(b)*A*(angles[j].value+(upper?3:0))
        +Wide(r)*(angles[j+(upper?1:0)].gradient+(upper?3:0));
    return I((num+(upper?Wide(S)*A-1:0))>>55);
}
I average(I v,I b){
    I twice=hinge<false>(6*S-12*v,12*b)+hinge<false>(2*S-12*v,12*b)
            -2*hinge<true>(S-12*v,12*b);
    return max(I(0),twice/6);
}
I tail(Range r2){
    if(r2.u>=sq(5*U))return 0;
    I first=root(r2.l)/(U/G), last=root(r2.u)/(U/G);
    if(first>last||first<G||last-first>128) return 0;
    return *std::min_element(lowerTail+first,lowerTail+last+1);
}

I term(Range rho2,I a,I b){
    Range r2=rho2+square(a,b);
    r2.l=max(r2.l,S);
    Range moved=rho2+square(a+T,b+T);
    moved.l=max(moved.l,S-T*(U-T));
    Range x=reciprocal(r2),z=reciprocal(moved);
    Range r=cube(x),u=cube(z);
    Range energy=u*(u-q)-2*(r*(r-q));
    Range f=(6*(x*r))*(2*r-q);
    Range disp{a*U,b*U};
    Range hess=(rho2*(12*(x*x*r)))*(7*r-2*q)-f;
    I exactUpper=(energy+L*disp*f+J*hess).u - tail(r2);
    return exactUpper;
}

void check(I s,I z,I h,const std::vector<Circle>& list,int depth){
    ++seen;
    maxDepth=max(maxDepth,depth);
    Range rho2{sq(s),sq(s+h)};
    Range near=rho2+square(z-U/2,z+h-U/2);
    if(near.u<S||near.l>=CUTOFF) {++discard;return;}
    I ask=term(rho2,z-U/2,z+h-U/2)+term(rho2,-z-h-U/2,-z-U/2);
    if(ask<=0){++proven;return;}
    std::vector<Circle> valid;
    valid.reserve(list.size());
    for(auto c:list){
        Range radial=square(s-c.h,s+h-c.h);
        Range height=square(z-c.z,z+h-c.z);
        if(radial.l+height.l>=S/2)continue;
        valid.push_back(c);
        I value=average(radial.u+height.u,2*(s+h)*c.h);
        ask-=midLow(c.w,value);
        if(ask<=0){++proven;return;}
    }
    if(h<=1){
        std::cerr<<"Undecided at "<<s<<","<<z<<" deficit "<<ask<<" of "<<S<<std::endl;
        throw std::logic_error("failed cover");
    }
    for(I dz:{h/2,I(0)})for(I ds:{h/2,I(0)})check(s+ds,z+dz,h/2,valid,depth+1);
}
} // namespace
int main(){
    I count,ell,lambda,Q;
    if(!(std::cin>>count>>ell>>lambda>>Q)||count<1||count>384||ell<0||ell>(I(1)<<34)
        ||lambda<0||lambda>(I(1)<<30)||Q<=0||Q>S/2) return 2;
    q={Q,Q+1}; L={ell*64,ell*64}; J={lambda*64,lambda*64};
    std::vector<Circle> list;
    for(I k=0;k<count;++k){
        I h,z,w;
        if(!(std::cin>>h>>z>>w)||h<0||h>2*U||z<0||z>2*U||w<0||w>S/64)return 2;
        list.push_back({2*h,2*z,64*w});
        list.push_back({2*h,-2*z,64*w});
    }
    for(auto& a:angles){
        if(!(std::cin>>a.value>>a.gradient)||min(a.value,a.gradient)<0||
            max(a.value,a.gradient)>S)return 2;
    }
    for(I i=G;i<5*G;++i) {
        if(!(std::cin>>lowerTail[i])||lowerTail[i]<0||lowerTail[i]>S)return 2;
    }
    check(0,0,4*U,list,0);
    if(4*(discard+proven)!=3*seen+1)return 2;
    std::cout<<"Certified "<<seen<<" boxes, "<<proven<<" verified leaves, "<<discard
        <<" outside, depth "<<maxDepth<<std::endl;
}
