// Exact integer certificate search and independent capacity checks.
// Usage: g++ -std=c++20 -O3 verify.cpp -o verify
//        ./verify < order8.txt
#include "flows.hpp"
#include <numeric>
#include <string>
#include <sstream>
using namespace flux;
using namespace std;
struct Pairing {
    int bad, a, b, orientation;
    Mass units;
};
struct Audit {
    Graph& g;
    int p,q;
    unordered_map<Key,int> index;
    vector<Pairing> ledger;
    vector<int> choices,demand;
    vector<Mass> balance;
    Mass proofs=0, rows=0;
    explicit Audit(Graph& graph):g(graph),p(int(g.good.size())),q(int(g.bad.size())),balance(p) {
        index.reserve(2*p);
        for(int a=0;a<p;a++)index.emplace(g.good[a].f.key,a);
    }
    // Check the output using both the actual directed edge masks and
    // capacities calculated before the search. Reverse all three flows
    // to account separately for the opposite orientation.
    void verify(int layer) {
        vector<Mass> paid(q),used(p);
        for(const Pairing& s:ledger) {
            check(s.bad>=0 && s.bad<q && s.a>=0 && s.a<p && s.b>=0 && s.b<p);
            check(s.units && s.a!=s.b && abs(s.orientation)==1);
            Flow bad=g.bad[s.bad].f,a=g.good[s.a].f,b=g.good[s.b].f;
            if(s.orientation<0)a=a.reverse();
            if(a.key+b.key!=bad.key)b=b.reverse();
            check(splits(bad,a,b));
            check(splits(bad.reverse(),a.reverse(),b.reverse()));
            addChecked(paid[s.bad],s.units);addChecked(used[s.a],s.units);addChecked(used[s.b],s.units);
        }
        for(int i=0;i<q;i++)check(paid[i]==twice(g.bad[i].weight[layer]));
        for(int i=0;i<p;i++)check(used[i]<=g.good[i].weight[layer]);
        addChecked(rows,ledger.size());addChecked(proofs,1);
    }
    bool step(int layer,int pass) {
        ledger.clear();choices.clear();demand.clear();
        for(int j=0;j<p;++j) {
            balance[j]=g.good[j].weight[layer];
            if(balance[j])choices.push_back(j);
        }
        for(int i=0;i<q;i++)
            if(g.bad[i].weight[layer]) demand.push_back(i);
        if(demand.empty())return true;
        sort(choices.begin(),choices.end(),[this](int a,int b) {
            return balance[a]!=balance[b]?balance[a]>balance[b]:a<b;
        });
        if(pass<2)
            sort(demand.begin(),demand.end(),[this,layer,pass](int a,int b) {
                Mass x=g.bad[a].weight[layer],y=g.bad[b].weight[layer];
                return x!=y ? (pass?x<y:x>y):a<b;
            });
        if(pass==2)reverse(demand.begin(),demand.end());
        for(int i:demand) {
            Mass d=twice(g.bad[i].weight[layer]);
            while(d) {
                Pairing pick{i,0,0,0,0};
                for(int a:choices) {
                    if(balance[a]<=pick.units)continue;
                    for(int dir:{1,-1}) {
                        Key bkey=g.bad[i].f.key-dir*g.good[a].f.key;
                        auto at=index.find(abs(bkey));
                        if(at==index.end())continue;
                        int b=at->second;
                        if(a==b)continue;
                        Mass cap=min({d,balance[a],balance[b]});
                        if(cap>pick.units)pick=Pairing{i,a,b,dir,cap};
                    }
                    if(pick.units==d)break;
                }
                if(!pick.units)return false;
                ledger.push_back(pick);
                balance[pick.a]-=pick.units; balance[pick.b]-=pick.units;
                d-=pick.units;
            }
        }
        verify(layer);
        return true;
    }
    int run() {
        for(int k=0;k<=g.n/2;k++) {
            bool ok=false;
            for(int pass=0;pass<3 && !ok;pass++)ok=step(k,pass);
            if(!ok)return k;
        }
        return -1;
    }
};
int main() {
    string line;
    Mass shapes=0,peri=0,checked=0,failed=0,layers=0,assignments=0;
    while(getline(cin,line)) {
        istringstream in(line);int h=0;
        check(bool(in>>h) && h>=1 && h<=11);
        set<Cell> cells;
        for(int i=0;i<h;i++) {
            int a=0,b=0;check(bool(in>>a>>b));check(cells.emplace(a,b).second);
        }
        string extra;check(!(in>>extra));
        Graph g(cells);g.setup();++shapes;
        if(g.inner)++peri;
        Audit a(g);
        int missed=a.run();
        if(missed<0) {
            ++checked;addChecked(layers,a.proofs);addChecked(assignments,a.rows);
        } else {
            ++failed;
            cerr<<"unresolved "<<shapes<<" degree "<<2*missed<<" shape "<<line<<endl;
        }
        if(shapes%500==0)cerr<<"through "<<shapes<<" failed "<<failed<<endl;
    }
    check(cin.eof() && shapes>0);
    cout<<"all "<<shapes<<" with_interior "<<peri<<" verified "<<checked<<" unresolved "<<failed
        <<" nontrivial_layers "<<layers<<" assignments "<<assignments<<endl;
    return failed?1:0;
}
