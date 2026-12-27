// Independent size and sign check against permutations of vertices.
// Enumerate assignments of columns to rows in I + [0 B; -B^T 0].
// No cycle generation or matching recurrences in the assignment DP.
#include "flows.hpp"
#include <sstream>
#include <string>
using namespace flux;
using namespace std;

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
        a[i]|=bit(i);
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
int main(){
    int h=0;
    string line;
    Mass quantity=0;
    while(getline(cin,line)) {
        istringstream in(line);
        check(bool(in>>h) && h>0 && h<=11);
        set<Cell> cells;
        for(int k=0;k<h;k++){
            int x,y;
            check(bool(in>>x>>y) && cells.emplace(x,y).second);
        }
        string extra;check(!(in>>extra));
        Graph g(cells);
        Totals count0=rows(cells,g);
        g.setup();
        Mass p=0,q=0;
        for(auto m:g.constant)addChecked(p,m);
        for(const Cover& c:g.good)for(auto m:c.weight)addChecked(p,twice(m));
        for(const Cover& c:g.bad)for(auto m:c.weight)addChecked(q,twice(m));
        check(p==count0.plus && q==count0.minus);
        ++quantity;
        if(quantity%2000==0)cerr<<"checked "<<quantity<<endl;
    }
    check(cin.eof() && quantity);
    cout<<"agreed on both signed counts and all adjacencies for "<<quantity<<" shapes"<<endl;
}
