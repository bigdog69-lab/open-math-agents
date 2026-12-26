// Adapted from Xinglang Zhang and Zhiqing Cui, pc-90225-contact, Apache-2.0.
// Source commit 092b156f2ac7e49d48ef57785c4a7576e072077b.
// Changes by bigdog69-lab with Codex, 26 December 2026.
// Added an interval bound for the transverse Hessian, changed threshold and resolution.
// Retain signed exterior contributions for a box with one interior site.

// Integer meridian cover. Input only from verify.py.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
#include <stdexcept>
using namespace std;
using I=int64_t;
using W=__int128;
constexpr I U=1<<20, P=1LL<<36, N=4096, D=8192;
constexpr I T=12*U*U;
I L, J, sn[N+1], area[4*D+1], offset_[4*D+1];
constexpr I qlo=32351271522LL, qhi=qlo+1;
static_assert(W(7355827511386641LL)*P/15625000000000000LL==qlo);
I sq(I x){return x*x;}
I down(I a,I b){return W(a)*b/P;} // for nonnegative quantities
I up(I a,I b){return (W(a)*b+P-1)/P;}
I root(I x){
    I a=sqrt(double(x));
    while (sq(a)>x)--a;
    while (sq(a+1)<=x)++a;
    return a;
}
struct Ring{I h,a,w;};
vector<Ring> rings;
// Enclose the integral of the positive part of m-b*(1-cos(theta)).
// We maximize a concave sequence; see paper.tex for the interpolation error.
I cap(I m,I b,bool upper){
    if (m<=0)return 0;
    W num;
    if(m>=2*b)num=W(m-b)*P;
    else{
        int l=0,r=N;
        W g=W(m-b)*(P/N);
        while(l<r){
            int i=(l+r)/2;
            if(g+W(b)*(sn[i+1]-sn[i])>0)l=i+1;
            else r=i;
        }
        num=g*l+W(b)*sn[l];
        if(upper)num+=W(b)*(1+P/(2*N*N));
    }
    return (num+(upper?T-1:0))/T;
}
// v and b use coordinate units squared. Each return value is scaled by P.
I kernel(I v,I b){
    v*=12;b*=12;
    if(v>=T/2)return 0;
    return max<I>(0,2*cap(T/2-v,b,false)+2*cap(T/6-v,b,false)-4*cap(T/12-v,b,true));
}
// Restrict to the cap from the lower radius. Round the denominator up.
I tail(I low,I high){
    int j=min<I>(4*D,root(low)/(U/D));
    if(!area[j])return 0;
    I r=(1+root(high))*(P/U);
    I t=W(P)*P/(r+offset_[j]);
    I k=down(t,t);
    I v=down(down(k,k),t);
    I part=down(W(area[j])*P/r,v);
    return down(down(part,qlo),P+6*down(P/64,t));
}
I near2(I lo,I hi){
    if(lo>0)return sq(lo);
    return hi<0?sq(hi):0;
}
// Bound the potential and force term for one endpoint.
I site(I s,I z,I e,int sign){
    I l=sign*z-U/2, h=l+sign*e;
    if(l>h)swap(l,h);
    I low=max(U*U,sq(s)+near2(l,h));
    I high=sq(s+e)+max(sq(l),sq(h));
    I a=W(U*U)*P/high, b=(W(U*U)*P+low-1)/low;
    I a3=down(a,down(a,a)), b3=up(b,up(b,b));
    I a6=down(a3,a3),b6=up(b3,b3);
    I f=12*down(a6,a)-6*up(qhi,up(b3,b));
    I g=12*up(b6,b)-6*down(qlo,down(a3,a));
    I m=max({l*f,l*g,h*f,h*g});
    I force=(W(m)*L)/(U*P)+1;
    // Average of the two transverse Hessian components. In terms of x=1/r^2
    // this equals 6*q*x^4-12*x^7 + s^2*(84*x^8-24*q*x^5).
    // a <= x <= b, and all powers are nonnegative.
    I a4=down(a3,a), b4=up(b3,b);
    I constant=6*up(qhi,b4)-12*down(a6,a);
    I slope=84*up(b4,b4)-24*down(qlo,down(a4,a));
    I transverse=constant + W(slope)*(slope>=0 ? sq(s+e) : sq(s))/(U*U)+1;
    I extra=W(J)*transverse/P+1;
    // The remaining endpoint moves inward by 9/64 after the other is removed.
    constexpr I step=9*U/64;
    constexpr I floor2=U*U-step*(U-step);
    I low2=max(floor2,sq(s)+near2(l+step,h+step));
    I high2=sq(s+e)+max(sq(l+step),sq(h+step));
    I c=W(U*U)*P/high2, d=(W(U*U)*P+low2-1)/low2;
    I c3=down(c,down(c,c)), d3=up(d,up(d,d));
    I moved=up(d3,d3)-down(qlo,c3);
    return 2*(up(qhi,b3)-a6)+moved+force+extra-tail(low,high);
}

I countBox=0, leaves=0, discarded=0, fails=0;
int deepest=0;
// A square with lower left (s,z), side e, all in units of 1/U.
void cover(I s,I z,I e,int depth,const vector<int>& candidates){
    if(fails>=5)return;
    ++countBox;
    deepest=max(deepest,depth);
    I low=sq(s)+near2(z-U/2,z+e-U/2);
    I high=sq(s+e)+max(sq(z-U/2),sq(z+e-U/2));
    if(high<U*U || low>=sq(13*U/4)){++discarded;return;}
    I required=site(s,z,e,1)+site(s,z,e,-1);
    if(required<=0){++leaves;return;}
    I supplied=0;
    vector<int> sub;
    sub.reserve(candidates.size());
    for(int i:candidates){
        auto [h,a,w]=rings[i];
        if(near2(s-h,s+e-h)+near2(z-a,z+e-a)>=U*U/2)continue;
        sub.push_back(i);
        I v=max(sq(s-h),sq(s+e-h))+max(sq(z-a),sq(z+e-a));
        supplied+=down(w,kernel(v,2*(s+e)*h));
        if(supplied>=required){++leaves;return;}
    }
    if(e==1){
        if(++fails<=5)cout<<"unresolved "<<s<<" "<<z<<" "<<required-supplied<<"\n";
        return;
    }
    for(I ds:{0L,e/2})for(I dz:{0L,e/2})cover(s+ds,z+dz,e/2,depth+1,sub);
}
int main(){
    int n;
    cin>>L>>J>>n;
    if(!(cin && L>=17*P/128 && L<=19*P/128 && J>=0 && 1000*W(J)<=3*P && n>0 && n<=384))return 2;
    vector<int> all;
    for(int i=0;i<n;i++){
        I h,a,w;
        if(!(cin>>h>>a>>w) || h<0 || a<0 || h>4*U || a>4*U || w<0 || w>P)return 2;
        for(int sign:{1,-1}){
            all.push_back(int(rings.size()));
            rings.push_back({h,sign*a,w});
        }
    }
    for(int j=0;j<=N;j++){
        if(!(cin>>sn[j]) || sn[j]<0 || sn[j]>P)return 2;
        if(j>=2 && sn[j]-sn[j-1]>sn[j-1]-sn[j-2])return 2;
    }
    for(int j=D;j<=4*D;j++){
        if(!(cin>>area[j]>>offset_[j]) || min(area[j],offset_[j])<0 ||
           max(area[j],offset_[j])>P)return 2;
    }
    cover(0,0,4*U,0,all);
    cout<<"boxes "<<countBox<<" tested leaves "<<leaves<<" maximum depth "<<deepest
        <<" outside "<<discarded<<" unresolved "<<fails<<"\n";
    if(fails)return 1;
    if(4*(leaves+discarded)!=3*countBox+1)return 2;
    cout<<"COVER VERIFIED\n";
}

