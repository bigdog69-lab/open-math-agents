// Exact integer certificate search and independent capacity checks.
// Usage: g++ -std=c++20 -O3 permute.cpp -o permute
//        ./permute < order12.txt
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
struct Totals {
    Mass plus=0, minus=0;
    void add(const Totals& other,bool odd) {
        addChecked(plus,odd?other.minus:other.plus);
        addChecked(minus,odd?other.plus:other.minus);
    }
};

Totals rows(const set<Cell>& cells,Graph& graph) {
    // Form the perimeter of each cell directly.
    set<Vertex> vertices;
    set<pair<Vertex,Vertex>> edges;
    for (auto [x,y]:cells) {
        array<Vertex,6> ring{Vertex{x,y,1},Vertex{x-1,y,0},Vertex{x-1,y,1},
            Vertex{x-1,y-1,0},Vertex{x,y-1,1},Vertex{x,y-1,0}};
        for(int j=0;j<6;j++) {
            vertices.insert(ring[j]);
            edges.insert(minmax(ring[j],ring[(j+1)%6]));
        }
    }
    vector<Vertex> v(vertices.begin(),vertices.end());
    int n=int(v.size());check(n==graph.n&&int(edges.size())==graph.m);
    vector<Mask> a(n), due(n);
    for (int i=0;i<n;i++) {
        for(int j=0;j<n;j++)if(edges.count(minmax(v[i],v[j])))a[i]|=bit(j);
        check(a[i]==graph.adj[i]);
    }
    // A simultaneous permutation of rows and columns preserves the sign.
    // Sweep in a direction with a small active set of columns.
    vector<int> order(n); iota(order.begin(),order.end(),0);
    vector<Vertex> best;
    int opt=n+1;
    for(auto [dx,dy]:vector<Cell>{{1,0},{0,1},{1,1},{2,1},{1,2},{1,-1}}) {
        auto height=[&](int i){
            const auto [x,y,b]=v[i];
            return dx*(3*x+2-b)+dy*(3*y+2-b);
        };
        sort(order.begin(),order.end(),[&](int i,int j){
            return std::pair{height(i),i}<std::pair{height(j),j};
        });
        Mask seen=0, cols=0;
        int cap=0;
        for(int i:order) {
            seen|=bit(i);
            cols|=bit(i)|a[i];
            // Columns still touched by unprocessed rows.
            Mask more=graph.all^seen;
            for(Mask t=more;t;t&=t-1) more|=a[first(t)];
            cap=max(cap,count(cols&more));
            if(cap>=opt)break;
        }
        if(cap<opt){
            opt=cap;
            best.clear();
            for(int i:order)best.push_back(v[i]);
        }
    }
    check(int(best.size())==n);
    v.swap(best);
    for(int i=0;i<n;++i) {
        a[i]=bit(i);
        for(int j=0;j<n;j++)if(edges.count(minmax(v[i],v[j])))a[i]|=bit(j);
        int last=n-1;while(!(a[i]&bit(last)))last--;
        due[last]|=bit(i);
    }
    unordered_map<Mask,Totals> state, next;
    state[0]={1,0};
    for(int i=0;i<n;i++) {
        next.clear();
        for(const auto& [old,c]:state) {
            Mask opt=a[i]&~old;
            while(opt) {
                int j=first(opt);opt&=opt-1;
                Mask fresh=old|bit(j);
                if(due[i]&~fresh)continue;
                // Inversions with previous rows and one minus for
                // each moving row of one colour.
                bool neg=((count(old>>(j+1))+(i!=j&&v[i][2]))%2!=0);
                next[fresh].add(c,neg);
            }
        }
        state.swap(next);
    }
    check(state.size()==1);
    return state.at(bit(n)-1);
}

void cross(const set<Cell>& cells,Graph& g) {
    Totals compare=rows(cells,g);
    Mass plus=0,minus=0;
    for(auto m:g.constant)addChecked(plus,m);
    for(const Cover& c:g.good)for(auto m:c.weight)addChecked(plus,twice(m));
    for(const Cover& c:g.bad)for(auto m:c.weight)addChecked(minus,twice(m));
    check(plus==compare.plus && minus==compare.minus);
}
int main() {
    string line;
    Mass shapes=0,peri=0,checked=0,failed=0,layers=0,assignments=0;
    while(getline(cin,line)) {
        istringstream in(line);int h=0;
        check(bool(in>>h) && h>=1 && h<=12);
        set<Cell> cells;
        for(int i=0;i<h;i++) {
            int a=0,b=0;check(bool(in>>a>>b));check(cells.emplace(a,b).second);
        }
        string extra;check(!(in>>extra));
        Graph g(cells);g.setup();cross(cells,g);++shapes;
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
