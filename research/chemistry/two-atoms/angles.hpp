// Integer lower bounds on necessary angles. All division here is on nonnegative integers.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <utility>
#include <vector>

namespace caps {
using std::array;
using std::pair;
using std::max;
using std::min;
using std::vector;
using i64=std::int64_t;
using wide=__int128_t;

constexpr int turn=16384, half=turn/2, scale=1024;
constexpr i64 one=i64(1)<<30;
inline void require(bool b) {
    if(!b) throw std::runtime_error("verification failed");
}
i64 isqrt(i64 x) {
    require(0<=x && x<=one*one);
    i64 a=0,b=one+1;
    while(b-a>1){
        i64 m=(a+b)/2;
        if(m*m>x)b=m;
        else a=m;
    }
    return a;
}

// For an integer k, lo[k]/one <= cos(2 pi k / turn) <= hi[k]/one.
// Use the half-angle identity in the first quadrant and symmetry in the second.
struct Cosines {
    array<i64,half+1> lo{},hi{};
    Cosines() {
        hi.fill(one+1);
        lo[0]=hi[0]=one;
        lo[half]=hi[half]=-one;
        lo[half/2]=hi[half/2]=0;
        for(int step=half/4; step; step/=2){
            for(int k=step;k<half/2;k+=2*step){
                require(hi[2*k]<=one && lo[2*k]>=-one);
                i64 a=(one+lo[2*k])*(one/2),b=(one+hi[2*k])*(one/2);
                lo[k]=isqrt(a);
                i64 r=isqrt(b);
                hi[k]=r+(r*r<b);
                lo[half-k]=-hi[k];
                hi[half-k]=-lo[k];
            }
        }
        for(int k=0;k<=half;k++)require(-one<=lo[k] && lo[k]<=hi[k] && hi[k]<=one);
    }
    int at(int p,int q)const{
        require(0<=p && p<=3*scale && 0<=q && q<=3*scale);
        i64 x=i64(p)*p,y=i64(q)*q,s=i64(scale)*scale;
        i64 num=(3*(x+y)-s)*s-x*y,den=8*s*p*q;
        if(num < -den)return turn;   // infeasible at this corner
        if(num >= den)return 0;       // includes a feasible pole
        int a=0,b=half+1;
        while(b-a>1){
            int k=(a+b)/2;
            if(wide(num)*one<=wide(den)*lo[k])a=k;
            else b=k;
        }
        return a;
    }
};

struct Band { int a,b,left=-1,right=-1; };
struct Problem {
    int n;          // number of code points
    int restricted; // indices below this bound do not count towards the quota
    int quota;
    vector<int> grid;
};

Problem example(int k) {
    const int s=scale;
    if(k==1){
        // 1162/1024 > 3/sqrt(7), 1774/1024 > sqrt(3).
        require(7*1162*1162>=9*s*s && 1774*1774>=3*s*s);
        return {11,4,3,{0,274,533,800,1162,1774}};
    }
    require(k==2);
    // 2269/1024 > (4+sqrt(7))/3.
    int t=3*2269-4*s;
    require(t>0 && t*t>=7*s*s);
    return {12,5,0,{0,294,556,875,1359,2269}};
}

struct Angles {
    int m;
    vector<Band> bands;
    vector<vector<int>> gap;
    explicit Angles(const Problem& p,int levels=7){
        auto g=p.grid;
        m=int(g.size())-1;
        for(int i=0;i<m;i++)bands.push_back({g[i],g[i+1]});
        int start=0;
        for(int level=0;level<levels;level++){
            int end=int(bands.size());
            for(int i=start;i<end;i++){
                int a=bands[i].a,b=bands[i].b,h=(a+b)/2;
                if(a==h)continue;
                bands[i].left=int(bands.size());
                bands.push_back({a,h});
                bands[i].right=int(bands.size());
                bands.push_back({h,b});
            }
            start=end;
        }
        Cosines tr;
        vector<int> pts;
        for(auto b:bands){
            pts.push_back(b.a);pts.push_back(b.b);
        }
        std::sort(pts.begin(),pts.end());
        pts.erase(std::unique(pts.begin(),pts.end()),pts.end());
        int L=int(pts.size());
        vector<vector<int>> dist(L,vector<int>(L));
        vector<int> idx(g.back()+1);
        for(int i=0;i<L;i++){
            idx[pts[i]]=i;
            for(int j=0;j<=i;j++)dist[i][j]=dist[j][i]=tr.at(pts[i],pts[j]);
        }
        int total=int(bands.size());
        gap.assign(total,vector<int>(total));
        for(int i=0;i<total;i++)for(int j=0;j<=i;j++){
            int a=idx[bands[i].a],b=idx[bands[i].b];
            int c=idx[bands[j].a],d=idx[bands[j].b];
            gap[i][j]=gap[j][i]=min({dist[a][c],dist[a][d],dist[b][c],dist[b][d]});
        }
    }
};
}
