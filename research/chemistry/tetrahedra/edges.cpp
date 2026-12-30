// Global edge integral for packings of unit regular tetrahedra.
// Exact fixed-point interval calculation. Use a C++20 compiler and keep
// assertions enabled. All numbers representing lengths or fractions
// are signed integers in units of 10^-8. No floating-point operations.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
#ifdef NDEBUG
#error Assertions must be enabled
#endif
using I = int64_t;
constexpr I D=100000000;
constexpr I ell=123*D/100, S=166*D/100, Y=982*D/1000;
constexpr I Charge=476*D/100;
constexpr I alpha=19591*D/100000;
constexpr I G[]={1793,1753,1713,1480,1405,853};
constexpr I radii[]={12,15,18,36,42,90};
I lo(I n,I d) { assert(d>0); return n/d-I(n%d<0); }
I hi(I n,I d) { return -lo(-n,d); }
I down(I a,I b) {return lo(a*b,D);}
I up(I a,I b) {return hi(a*b,D);}
I sq(I a) {return down(a,a);}
I sqU(I a) {return up(a,a);}
I pos(I a) {return max<I>(a,0);}
I root(I v) {
    if(v<=0) return 0;
    I n=v*D, z=I(1)<<((bit_width(uint64_t(n))+1)/2);
    while(true) {
        I y=(z+n/z)/2;
        if(y>=z) break;
        z=y;
    }
    assert(z*z<=n && n<(z+1)*(z+1));
    return z;
}
I rootU(I v) {return v<=0?0:root(v)+1;}
I absmin(I a,I b) {return max<I>(0,max(a,-b));}

// Trace of an edge owner on the sphere of radius s, normalized by
// sphere area. u is a lower bound for the foot's distance from the
// nearer endpoint, and the transverse distance lies in [x,y].
I trace(I u,I x,I y,I s) {
    if(y>=s) return 0;
    I l=lo(D*x,s), t=hi(D*y,s);
    I v=root(D-sqU(t)), V=rootU(D-sq(l));
    // The polynomial f decreases throughout [0,1].
    I t2=sq(t);
    I f=alpha-up(28868000,t)+down(7500000,t2)+down(1030000,sq(t2))
        +down(320000,down(sq(t2),t2));
    I ans=D;
    for(int j=-9;j<10;j++) {
        I a=max<I>(-81700000,j*(D/10)), c=(j+1)*(D/10);
        I q=lo((u+down(down(a,a<0?y:x),a<0?70710679:70710678))*D,s);
        I B=D;
        if(q>=0) {
            I w=rootU(3*D-2*sq(q));
            I left=q<D?-D:lo(-2*q-w,3), right=hi(-2*q+w,3);
            B=hi(pos(min(V,right)-max(-V,left)),2);
        }
        I p=f-up(B,19600000-down(18300000,l));
        I z;
        if(c<=0)
            z=down(alpha+down(18300000,down(-c,l)),pos(v-B));
        else
            z=down(alpha,v)-up(28868000,up(c,t))
               -up(B,19600000-down(18300000,down(c,l)));
        ans=min(ans,max(p,z));
    }
    return pos(ans);
}

long long counts[6]={};
void multi(int i,I m,I n,I x,I y) {
    ++counts[i];
    // The active point's capped distance to its nearer end is in [m,n].
    I rad=hi(47140453*radii[i]*n,200*D);
    if(x>=rad) return;
    I u=m-rootU(sqU(rad)-sq(x));
    I val=trace(u,x,y,Y);
    if(val>=G[i]*(D/10000)) return;
    if(max(n-m,y-x)<=2) {
        cerr<<"multiplicity unresolved "<<i<<" "<<m<<" "<<n<<" "<<x<<" "<<y<<" "<<val<<endl;
        exit(1);
    }
    if(n-m>2*(y-x)) {
        I b=(m+n)/2;
        multi(i,m,b,x,y); multi(i,b,n,x,y);
    } else {
        I b=(x+y)/2;
        multi(i,m,n,x,b); multi(i,m,n,b,y);
    }
}

// A lower bound for distance squared to the circular cone when
// squared radius is at least R and axial coordinate is at most z.
I cone(I R,I z) {
    if(R<=0 || (z>=0 && sqU(z)>=R)) return 0;
    if(z<0 && 9*sq(z)>=R) return R;
    I h=root(R-sqU(z));
    return sq(pos(lo(down(282842712,h)-z,3)));
}

// Upper loss integral, normalized by 3/4. The unit direction of
// the edge has axial component 2q/(1+q^2) with q in [a,b].
I loss(I v,I x,I y,I a,I b,int steps) {
    I p=absmin(a,b), w=sq(p);
    I perp=hi((D-w)*D,D+w);
    I A=lo(2*a*D,D+(a>=0?sqU(a):sq(a)));
    I B=hi(2*b*D,D+(b>=0?sq(b):sqU(b)));
    I x2=sq(x), offset=up(y,perp);
    auto height=[&](I t)->I {
        I r=x2+sq(t);
        I f=sqU(min(D,hi(v+t,2)))-r;
        if(f<=0) return 0;
        I z=offset+up(t,t>=0?B:A);
        return pos(f-lo(6*cone(r,z),5));
    };
    I low=max(-D,ell-v);
    if(low>=D) return 0;
    I h=hi(D-low,steps);
    I t=low, val=height(t), integral=0;
    // Correct the trapezoid on each piece for curvature 11/5.
    I err=hi(11*sqU(h),30);
    for(int i=0;i<steps;i++) {
        I s=low+lo((D-low)*(i+1),steps);
        // The cap breaks the lower curvature bound at its corner.
        I corner=2*D-v;
        if(t<corner && corner<s) {
            I mid=height(corner);
            integral+=up(corner-t,hi(val+mid,2)+err);
            t=corner;
            val=mid;
        }
        I val2=height(s);
        integral+=up(s-t,hi(val+val2,2)+err);
        val=val2;
        t=s;
    }
    return hi(3*integral,4);
}

long long pairs_seen=0, directions_seen=0;
bool all_directions(I v,I x,I y,I a,I b,I cap,int depth) {
    ++directions_seen;
    if(loss(v,x,y,a,b,depth<6?28:72)<=cap) return true;
    // A few test directions speed up rejection of a wide box.
    if(depth==0 && loss(v,x,y,0,0,96)>cap) return false;
    if(depth>=10 || b-a<3)
        return loss(v,x,y,a,b,180)<=cap;
    I c=lo(a+b,2);
    return all_directions(v,x,y,a,c,cap,depth+1) &&
           all_directions(v,x,y,c,b,cap,depth+1);
}
void vertex(I u,I v,I x,I y) {
    ++pairs_seen;
    if(v*v<=3*x*x || x>=D) return;
    I cap=down(Charge,trace(u,x,y,S));
    if(all_directions(v,x,y,-D,D,cap,0)) return;
    if(max(v-u,y-x)<5000) {
        cerr<<"charge unresolved "<<u<<" "<<v<<" "<<x<<" "<<y<<" cap "<<cap<<endl;
        exit(1);
    }
    if(v-u>2*(y-x)) {
        I q=(u+v)/2;
        vertex(u,q,x,y); vertex(q,v,x,y);
    } else {
        I q=(x+y)/2;
        vertex(u,v,x,q); vertex(u,v,q,y);
    }
}
int main() {
    for(int i=0;i<6;i++) {
        multi(i,ell,2*D,0,D/2);
        cout<<"Trace "<<G[i]<<"/10000, boxes "<<counts[i]<<endl;
    }
    vertex(ell/2,3*D,0,D);
    cout<<"Charge "<<Charge<<"/"<<D<<", boxes "<<pairs_seen
        <<", direction checks "<<directions_seen<<endl;
    cout<<"Global geometric inequalities passed."<<endl;
}
