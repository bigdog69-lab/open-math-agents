// A deliberately small checker for the positive-hint part of text LRAT.
// A clause is accepted only if its negation leads to a unit-propagation conflict.
// Deletions are optional for soundness, so this checker retains every clause.
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <climits>
#include <vector>
using namespace std;

[[noreturn]] void fail(const char *msg) {
    fprintf(stderr, "LRAT check failed. %s\n", msg);
    exit(1);
}

struct Reader {
    FILE *fp;
    explicit Reader(const char* name) : fp(fopen(name,"rb")) {
        if (!fp) fail("cannot open input");
    }
    int token() {
        int c;
        do c = getc_unlocked(fp); while (c==' ' || c=='\t' || c=='\r' || c=='\n');
        if (c=='d') return INT_MIN;
        int sign = 1;
        if (c=='-') { sign=-1; c=getc_unlocked(fp); }
        if (c<'0'||c>'9') fail("expected integer");
        int v=0;
        do {
            if (v>100000000) fail("integer too large");
            v=10*v+(c-'0');
            c=getc_unlocked(fp);
        } while(c>='0' && c<='9');
        if(c!=' '&&c!='\t'&&c!='\r'&&c!='\n'&&c!=EOF)fail("bad delimiter");
        return sign*v;
    }
};

int main(int argc,char**argv) {
    if (argc!=3) fail("pass a header-first DIMACS file and a text LRAT proof");
    Reader dimacs(argv[1]), pr(argv[2]);
    int n=0,m=0;
    if(fscanf(dimacs.fp,"p cnf %d %d",&n,&m)!=2 || n<1 || m<1)fail("bad header");
    vector<vector<int>> db(1);
    vector<int> val(n+1,0),trail;
    auto clause = [&](Reader& r, int first) {
        vector<int> line;
        for (int x=first; x; x=r.token()) {
            if (x < -n || x>n) fail("bad literal");
            line.push_back(x);
        }
        return line;
    };
    for(int i=1;i<=m;++i)db.push_back(clause(dimacs,dimacs.token()));
    // A demand with no available link may already give a literal-free
    // input clause. This is a direct contradiction, with zero learned steps.
    for(int i=1;i<=m;++i)if(db[i].empty()){
        printf("VERIFIED 0\n");
        return 0;
    }
    auto setlit = [&](int lit) {
        int v=abs(lit),b=lit>0?1:-1;
        if (val[v]==-b) return false;
        if(!val[v]) { val[v]=b; trail.push_back(v); }
        return true;
    };
    for (;;) {
        int id=pr.token(),first=pr.token();
        if (first==INT_MIN) {
            while (pr.token()!=0) {}
            continue;
        }
        if (id<0 || size_t(id)!=db.size()) fail("expected consecutive clause identifiers");
        auto next=clause(pr,first);
        for(int i: trail)val[i]=0;
        trail.clear();
        bool conflict=false;
        for (int a:next) if(!setlit(-a)) conflict=true;
        for(int h=pr.token(); h; h=pr.token()){
            if(h<1||h>=id)fail("hint is not a previous positive clause identifier");
            if(conflict)continue;
            bool satisfied=false;
            int unit=0;
            for(int a:db[h]){
                int value = a>0 ? val[a] : -val[-a];
                if(value==1){satisfied=true;break;}
                if(value==0){
                    if(unit!=0 && unit!=a)fail("hint has multiple unassigned literals");
                    unit=a;
                }
            }
            if(satisfied) fail("satisfied hint");
            if(!unit || !setlit(unit))conflict=true;
        }
        if(!conflict)fail("no contradiction");
        if(next.empty()) {
            printf("VERIFIED %d\n",id-m);
            return 0;
        }
        db.push_back(std::move(next));
    }
}
