// Independent enumeration by a depth-first traversal with a forbidden set.
// g++ -O3 -std=c++20 fixed.cpp -o fixed
// ./fixed 12 < catalog/order12.txt
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using namespace std;
constexpr int limit=12, width=32, start=width*2+16, space=width*18;
constexpr int dir[6]={1,width,width-1,-1,-width,1-width};
using Count=uint64_t;
using Histogram=array<Count,2*limit+2>;
using Cells=vector<int>;
void require(bool ok) {
    if (!ok) throw runtime_error("fixed enumeration check failed");
}
struct Enumerate {
    int n;
    Count connected=0;
    Histogram freeOfHoles{};
    bool present[space]{},listed[space]{};
    int boundary[6*limit+1]{};
    explicit Enumerate(int order):n(order) {
        listed[start]=true;
        boundary[0]=start;
        visit(0,1,1,0,0);
    }
    // At this level all earlier entries are either occupied or forbidden.
    // Each sibling skips the preceding choices. Add fresh cells to the end.
    void visit(int left,int cap,int depth,int edges,int triangles) {
        for (int i=left;i<cap;i++) {
            int s=boundary[i],e=edges,v=triangles,end=cap;
            for(int k=0;k<6;k++) {
                int t=s+dir[k];
                if(present[t]) {
                    ++e;
                    if(present[s+dir[(k+1)%6]]) ++v;
                }
                if(depth<n && t>=start && !listed[t]) {
                    listed[t]=true;
                    boundary[end++]=t;
                }
            }
            if(depth==n) {
                ++connected;
                // Euler characteristic = cells - adjacent pairs + triples.
                require(n-e+v<=1 && v<int(freeOfHoles.size()));
                if(n-e+v==1) ++freeOfHoles[v];
            } else {
                present[s]=true;
                visit(i+1,end,depth+1,e,v);
                present[s]=false;
            }
            for(int j=cap;j<end;j++)listed[boundary[j]]=false;
        }
    }
};
using Pair=pair<int,int>;
using List=vector<Pair>;
int orbit(const List& shape) {
    set<List> images;
    List z=shape;
    for(int k=0;k<6;k++) {
        for (int reflect=0;reflect<2;reflect++) {
            List a=z;
            if(reflect)for(auto& [x,y]:a) {x+=y; y=-y;}
            sort(a.begin(),a.end());
            auto [u,v]=a.front();
            for(auto& [x,y]:a) {x-=u; y-=v;}
            images.insert(a);
        }
        for (auto& p:z) {
            auto [x,y]=p;
            p={-y,x+y};
        }
    }
    require(*images.begin()==shape);
    return int(images.size());
}
// On each input, count connected cells and flood the complement. Vertices
// of triple incidence are counted by their Cartesian integer labels.
int inspect(const List& shape) {
    const int r=int(shape.size());
    set<int> inside,outside;
    map<Pair,int> hits;
    for(auto [x,y]:shape) {
        require(0<=x && x<r && -r<y && y<r);
        require(inside.insert(start+width*x+y).second);
        for(auto [i,j]:List{{1,1},{-1,2},{-2,1},{-1,-1},{1,-2},{2,-1}})
            ++hits[{3*x+i,3*y+j}];
    }
    for(int x=-1;x<=r;x++) for(int y=-r;y<=r;y++) {
        int z=start+width*x+y;
        if(!inside.count(z))outside.insert(z);
    }
    for(set<int>* region:{&inside,&outside}) {
        require(!region->empty());
        Cells stack{*region->begin()};
        region->erase(stack[0]);
        while(!stack.empty()) {
            int t=stack.back(); stack.pop_back();
            for(int d:dir)if(region->erase(t+d))stack.push_back(t+d);
        }
        require(region->empty());
    }
    int triples=0;
    for(auto [pt,k]:hits) {
        require(k>=1 && k<=3);
        triples+=(k==3);
    }
    return triples;
}
}
int main(int argc,char** argv) {
    require(argc==2);
    int n=stoi(argv[1]);
    require(n>=1 && n<=limit);
    Enumerate independent(n);
    Histogram input{},fixed{};
    map<int,Count> orbits;
    string line,extra;
    List prev;
    while(getline(cin,line)) {
        istringstream in(line);
        int r=0; require(bool(in>>r) && r==n);
        List shape(n);
        for(auto& [x,y]:shape)require(bool(in>>x>>y));
        require(!(in>>extra) && prev<shape);
        int interior=inspect(shape);
        int multiplicity=orbit(shape);
        ++orbits[multiplicity];
        ++input.at(interior);
        fixed.at(interior)+=multiplicity;
        prev=shape;
    }
    require(cin.eof() && fixed==independent.freeOfHoles);
    Count total=0,raw=0;
    for (int i=0;i<int(fixed.size());i++) {
        if(!fixed[i])continue;
        cout<<"interior "<<i<<" free "<<input[i]<<" fixed "<<fixed[i]<<'\n';
        total+=input[i];raw+=fixed[i];
    }
    for(auto [k,c]:orbits)cout<<"orbit "<<k<<" shapes "<<c<<'\n';
    cout<<"order "<<n<<" fixed_connected "<<independent.connected
        <<" fixed_hole_free "<<raw<<" free_hole_free "<<total<<'\n';
}

