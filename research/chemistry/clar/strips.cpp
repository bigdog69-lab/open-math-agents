// Enumerate all connected alternating interface posets with a given tier count.
// C++17, GMP. Keep assertions enabled. The proof explains each transformation.
#include <gmpxx.h>
#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Key=uint64_t;
using Limbs=vector<mp_limb_t>;
constexpr int MaxT=15;
int cut(int s){
    // n+1 >= ((s+1)^(3/2)+3s-1)/4, exactly.
    int n=s;
    while((4*n+5-3*s)*(4*n+5-3*s)<(s+1)*(s+1)*(s+1))++n;
    return n;
}
struct Node{Key x; int size;};
struct Edge{int i,j;};
struct Stats{
    long long patterns=0,reps=0,states=0,edges=0,lengths=0,tests=0,fail=0;
    int maxS=0,maxN=0;
};
struct Board{
    int t,s=1,h[MaxT]={1},dir[MaxT]={},offset[MaxT]={};
    vector<Node> ideals;
    vector<Edge> sweep;
    vector<size_t> where;
    Limbs mem;
    int w;
    void rec(int k,int j,Key x,int size){
        if(j<0||j>h[k])return;
        x|=Key(j)<<(4*k);
        size+=j;
        if(k==t-1){ideals.push_back({x,size});return;}
        rec(k+1,j,x,size);rec(k+1,j+dir[k],x,size);
    }
    Board(const string& word,int n){
        t=word.size()+1;
        assert(t<=MaxT);
        for(int i=0;i+1<t;i++){
            char c=word[i];
            h[i+1]=h[i]+(c=='U')-(c=='D');
            assert(h[i+1]>0&&h[i+1]<16);
            s+=h[i+1];
            dir[i]=(c=='U'||c=='R')?1:-1;
            offset[i+1]=offset[i]-dir[i];
        }
        assert(h[t-1]==1);
        int limit=n?n:cut(s)-1;
        mpz_class cap;mpz_ui_pow_ui(cap.get_mpz_t(),2*limit+1,s);
        w=(mpz_sizeinbase(cap.get_mpz_t(),2)+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;
        rec(0,0,0,0);rec(0,1,0,0);
        unordered_map<Key,int> id;
        id.reserve(2*ideals.size());
        int last=-1;
        for(int i=0;i<(int)ideals.size();i++){
            assert(id.count(ideals[i].x)==0);
            id[ideals[i].x]=i;
            if(ideals[i].size==s)last=i;
        }
        assert(last>=0&&ideals[0].size==0);
        swap(ideals.back(),ideals[last]);
        id[ideals[last].x]=last;id[ideals.back().x]=ideals.size()-1;
        vector<vector<Edge>> by(4*t*t+1);
        size_t used=0;
        for(int i=0;i<(int)ideals.size();i++){
            Key x=ideals[i].x;where.push_back(used);used+=w*(ideals[i].size+1);
            for(int k=0;k<t;k++){
                int j=(x>>(4*k))&15;
                if(!j)continue;
                auto it=id.find(x-(Key(1)<<(4*k)));
                if(it==id.end())continue;
                int level=t+offset[k]+2*(j-1);
                assert(level>=0&&level<4*t);
                by.at(level*t+k).push_back({i,it->second});
            }
        }
        for(auto& a:by)sweep.insert(sweep.end(),a.begin(),a.end());
        mem.assign(used,0);mem[0]=1;
    }
    void add(Edge e,int shift){
        int n=w*ideals[e.i].size;
        assert(n==w*(ideals[e.j].size+1));
        auto to=mem.data()+where[e.i]+shift;
        auto from=mem.data()+where[e.j];
        auto carry=mpn_add_n(to,to,from,n);assert(!carry);
    }
    void check(const string& word,Stats& all,int n=0){
        all.states+=ideals.size();all.edges+=sweep.size();
        int limit=n?n:cut(s)-1;
        all.maxS=max(all.maxS,s);all.maxN=max(all.maxN,limit);
        vector<mpz_class> r(s+1);
        for(int index=0;index<=limit;index++){
            for(auto e:sweep)add(e,0);
            if(index){
                all.lengths++;
                int top=0;
                for(int k=0;k<=s;k++){
                    mpz_import(r[k].get_mpz_t(),w,-1,sizeof(mp_limb_t),0,GMP_NAIL_BITS,mem.data()+where.back()+k*w);
                    if(r[k]>0)top=k;
                }
                if(n){
                    cout<<index;
                    for(int k=0;k<=top;k++)cout<<" "<<r[k];
                    cout<<"\n";
                }
                assert(r[0]>0&&top>=1);
                bool falling=false;
                for(int k=1;k<=top;k++){
                    assert(r[k]>0);
                    if(falling&&r[k]>r[k-1]){
                        cerr<<"VALLEY "<<word<<" "<<index<<" "<<k<<endl;abort();
                    }
                    if(r[k]<r[k-1])falling=true;
                    if(k<top){
                        ++all.tests;
                        if(r[k]*r[k]<r[k-1]*r[k+1]){
                            ++all.fail;
                            if(all.fail<12)cerr<<"LC failure "<<word<<" "<<index<<" "<<k<<" "<<r[k-1]<<" "<<r[k]<<" "<<r[k+1]<<endl;
                        }
                    }
                }
            }
            if(index==limit)break;
            for(auto p=sweep.rbegin();p!=sweep.rend();++p)add(*p,w);
        }
    }
};
string dual(string s){
    for(char& c:s){
        if(c=='L')c='R';
        else if(c=='R')c='L';
    }
    return s;
}
string flip(string s){
    reverse(s.begin(),s.end());
    for(char& c:s){
        if(c=='D')c='U';
        else if(c=='U')c='D';
    }
    return s; // reverse tier order and take the dual
}
void scan(Stats& all,int t,int u,const string& path){
    if(u<1||u>t-int(path.size()))return;
    if(int(path.size())==t-1){
        assert(u==1);all.patterns++;
        if(path>dual(path)||path>flip(path)||path>dual(flip(path)))return;
        all.reps++;
        Board B(path,0);B.check(path,all);
        if(all.reps%25000==0)cerr<<t<<" done "<<all.reps<<endl;
        return;
    }
    for(char c:string("DLRU"))scan(all,t,u+(c=='U')-(c=='D'),path+c);
}
int main(int argc,char**argv){
    assert(argc==2||argc==3);
    auto start=chrono::steady_clock::now();
    Stats all;
    if(argc==3){
        string p=argv[1];int n=stoi(argv[2]);assert(n>0);
        Board B(p,n);B.check(p,all,n);return 0;
    }
    int t=stoi(argv[1]);assert(t>0&&t<=MaxT);
    scan(all,t,1,"");
    long long cats=1;
    for(int k=1;k<=t;k++)cats=cats*(4*k-2)/(k+1);
    assert(all.patterns==cats);
    cout<<t<<" "<<all.patterns<<" "<<all.reps<<" "<<all.maxS<<" "<<all.maxN<<" "<<all.states<<" "<<all.edges<<" "<<all.lengths<<" "<<all.tests<<" "<<all.fail<<endl;
    cerr<<"t "<<t<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
