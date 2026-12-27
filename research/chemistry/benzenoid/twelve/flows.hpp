// Weighted directed cycle families of a hole-free polyhex.
// Build adjacencies from the triangular grid and enumerate cycles directly.
#pragma once
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

namespace flux {
using Mask = std::uint64_t;
using Mass = std::uint64_t;
using Key = std::int64_t;
using Cell = std::pair<int,int>;
using Vertex = std::array<int,3>;
using Triple = std::array<Cell,3>;
using Poly = std::array<Mass,26>;
inline void check(bool v) { if (!v) throw std::runtime_error("cover check failed"); }
inline int first(Mask m) { check(m!=0); return __builtin_ctzll(m); }
inline Mask bit(int i) { check(i>=0 && i<64); return Mask(1)<<i; }
inline int count(Mask m) { return __builtin_popcountll(m); }
inline void addChecked(Mass& out, Mass x) {
    check(std::numeric_limits<Mass>::max()-out >= x);
    out+=x;
}
inline Mass twice(Mass x) { addChecked(x,x); return x; }

struct Flow {
    Mask up=0, down=0;
    Key key=0;
    Flow reverse() const { return {down,up,-key}; }
    Flow add(const Flow& y) const {
        check(((up|down)&(y.up|y.down))==0);
        return {up|y.up,down|y.down,key+y.key};
    }
    bool operator==(const Flow& y) const {
        return up==y.up && down==y.down && key==y.key;
    }
};
// Confirm equality in the full oriented edge set after every lookup.
inline bool splits(Flow target,Flow x,Flow y) {
    if(x.key+y.key!=target.key) return false;
    if((x.up&y.up)||(x.down&y.down)) return false;
    Mask a=x.up|y.up, b=x.down|y.down;
    return (a&~b)==target.up && (b&~a)==target.down;
}
struct Ring { Mask sites; Flow f; };
struct Cover { Flow f; Poly weight; int size; };
inline Triple faces(Vertex v) {
    auto [x,y,b]=v;
    if(b) return {Cell{x,y}, Cell{x+1,y}, Cell{x,y+1}};
    return {Cell{x+1,y},Cell{x,y+1},Cell{x+1,y+1}};
}
struct Graph {
    int n=0, m=0, h=0, inner=0;
    Mask all=0;
    std::array<Mask,50> adj{};
    Flow e[50][50]{};
    std::vector<Ring> rings;
    std::vector<Cover> good,bad;
    std::unordered_map<Mask,Poly> cache;
    Poly constant{};
    explicit Graph(const std::set<Cell>& cells) {
        h=int(cells.size()); check(h>=1 && h<=12);
        std::set<Vertex> S;
        for(auto [a,b]:cells) {
            check(std::abs(static_cast<long long>(a))<=100 && std::abs(static_cast<long long>(b))<=100);
            S.insert({a,b,1}); S.insert({a-1,b,1}); S.insert({a,b-1,1});
            S.insert({a-1,b-1,0}); S.insert({a-1,b,0}); S.insert({a,b-1,0});
        }
        std::vector<Vertex> v(S.begin(),S.end()); n=int(v.size());
        check(n<=50);
        all=bit(n)-1;
        std::vector<int> components;
        for(int i=0;i<n;i++) components.push_back(i);
        Key code=1; int chords=0;
        for(int i=0;i<n;i++) {
            int hits=0;
            for(auto c:faces(v[i])) hits+=int(cells.count(c));
            if(hits==3) ++inner;
            for(int j=0;j<i;j++) {
                int both=0;bool used=false;
                for(auto u:faces(v[i])) for(auto w:faces(v[j]))
                    if(u==w) { ++both; used=used||cells.count(u); }
                if(both!=2||!used) continue;
                check(v[i][2]!=v[j][2]);
                adj[i]|=bit(j);adj[j]|=bit(i);
                Key label=0;
                if(components[i]==components[j]) {
                    check(chords<h); ++chords; label=code; code*=7;
                } else {
                    int old=components[i],fresh=components[j];
                    for(int& c:components) if(c==old)c=fresh;
                }
                e[j][i]=Flow{bit(m++),0,label}; e[i][j]=e[j][i].reverse();
            }
        }
        check(m==n+h-1 && chords==h && n<=4*h+2);
        for(int i=0;i<n;i++) {
            check(components[i]==components[0]);
            check(count(adj[i])>=2 && count(adj[i])<=3);
        }
    }
    // Each cycle starts at its least vertex. Keep just the direction
    // whose second vertex precedes the final vertex.
    void visit(int a,int b,int x,Mask path,Flow f) {
        if((adj[x]&bit(a)) && b<x) {
            Flow g=f.add(e[x][a]);
            check(g.key!=0 && count(path)>=6 && count(path)%2==0);
            rings.push_back({path,g});
        }
        Mask left=adj[x]&~path&~(bit(a)-1);
        while(left) {
            int y=first(left);left&=left-1;
            visit(a,b,y,path|bit(y),f.add(e[x][y]));
        }
    }
    // Reachability in the subgraph induced by the remaining vertices.
    Mask component(Mask mask) const {
        Mask next=bit(first(mask)),seen=next;
        while(next) {
            int j=first(next);
            next&=next-1;
            Mask fresh=adj[j]&mask&~seen;
            seen|=fresh;
            next|=fresh;
        }
        return seen;
    }
    // Ordinary matchings account for exactly the remaining 2-cycles.
    const Poly& match(Mask mask) {
        auto at=cache.find(mask);
        if(at!=cache.end())return at->second;
        Poly p{};
        if(mask==0)p[0]=1;
        else {
            Mask comp=component(mask);
            if(comp!=mask) {
                Mask rest=mask^comp;
                const Poly& a=match(comp);
                const Poly& b=match(rest);
                const int h=count(comp)/2, t=count(rest)/2;
                for(int i=0;i<=h;i++) if(a[i])
                    for(int j=0;j<=t;j++) if(b[j]) {
                        Mass c;
                        check(!__builtin_mul_overflow(a[i],b[j],&c));
                        addChecked(p[i+j],c);
                    }
                return cache.emplace(mask,p).first->second;
            }
            int x=first(mask);
            for(Mask cand=mask;cand;cand&=cand-1) {
                int y=first(cand);
                if(count(mask&adj[y])<=1){x=y;break;}
            }
            Mask rem=mask^bit(x);
            p=match(rem);
            Mask left=rem&adj[x];
            while(left) {
                int y=first(left);left&=left-1;
                auto& q=match(rem^bit(y));
                for(int j=1;j<=count(mask)/2;j++)addChecked(p[j],q[j-1]);
            }
        }
        return cache.emplace(mask,p).first->second;
    }
    // The first cycle fixes global reversal. Each later cycle can be
    // oriented independently. Zero-current configurations are separate.
    void collect(int start,Mask used,Flow f,bool minus) {
        if(used) {
            const int k=count(used)/2;
            Cover row{f.key>0 ? f : f.reverse(),{},k};
            check(row.f.key>0);
            auto& p=match(all^used);
            for(int j=k;j<=n/2;j++)row.weight[j]=p[j-k];
            (minus?bad:good).push_back(row);
        }
        for(int i=start;i<(int)rings.size();i++) {
            const auto& g=rings[i];if(used&g.sites)continue;
            bool sign=minus^(count(g.sites)%4==0);
            collect(i+1,used|g.sites,f.add(g.f),sign);
            if(used)collect(i+1,used|g.sites,f.add(g.f.reverse()),sign);
        }
    }
    void setup() {
        for(int i=0;i<n;i++) {
            Mask a=adj[i]&~(bit(i)-1);
            while(a) {
                int j=first(a);a&=a-1;
                visit(i,j,j,bit(i)|bit(j),e[i][j]);
            }
        }
        collect(0,0,Flow{},false);
        constant=match(all);
        std::set<Key> distinct;
        for(auto ptr:{&good,&bad})for(auto& r:*ptr)check(distinct.insert(r.f.key).second);
        if(!inner)check(bad.empty());
    }
};
}
