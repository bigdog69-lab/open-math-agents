// Construct binary exclusion trees for the finite spherical codes.
#include "nat.hpp"
#include <fstream>
#include <string>
#include <set>
#include <sstream>
#include <iomanip>
using namespace std;
using namespace caps;
constexpr int M=12, T=turn;
using I=array<int,M>;
using D=array<I,M>;
int n,kind,threshold,quota,cap,mode,lowerClass,upperClass;
int cuts[5];
vector<int> pts;
vector<Band> pool;
vector<vector<int>> distm;
int baseIndex[4];
int newband(int l,int r,int level) {
    int idx=int(pool.size());
    pool.push_back({pts[l],pts[r],idx,idx});
    if(level==2) {
        int i=0;
        for(int t:{274,740,threshold})if(pts[l]>=t)i++;
        baseIndex[i]=idx;
    }
    if(r-l<=1)return idx;
    int h=(l+r)/2;
    if(level<2){
        int x=level==0?740:(pts[l]==0?274:threshold);
        h=int(lower_bound(pts.begin(),pts.end(),x)-pts.begin());
        require(pts[h]==x);
    }else{
        int c=int(lower_bound(pts.begin()+l,pts.begin()+r,(pts[l]+pts[r])/2)-pts.begin());
        int b=int(upper_bound(pts.begin()+l,pts.begin()+r,(pts[l]+pts[r])/2)-pts.begin())-1;
        if(mode&32)h=c;
        if(mode&64)h=b;
        if(mode&128)h=(c+h)/2;
        if(mode&256)h=(b+h)/2;
        h=clamp(h,l+1,r-1);
    }
    require(l<h&&h<r);
    int x=newband(l,h,level+1),y=newband(h,r,level+1);
    pool[idx].left=x;pool[idx].right=y;
    return idx;
}
void prepare(const string& path) {
    set<int> gr{0,274,740,threshold,cap};
    ifstream in(path);require(in.good());int x;
    while(in>>x){require(0<=x&&x<=cap);gr.insert(x);}
    pts.assign(gr.begin(),gr.end());
    newband(0,int(pts.size())-1,0);
    int m=int(pool.size());
    distm.assign(m,vector<int>(m));
    Cosines cs;
    for(int i=0;i<m;i++)for(int j=0;j<m;j++){
        int w=T;
        for(int a:{pool[i].a,pool[i].b})for(int b:{pool[j].a,pool[j].b})w=min(w,cs.at(a,b));
        distm[i][j]=min(w,T/2+1);
    }
}
void tables(const string& name) {
    ofstream out(name);out.exceptions(ios::badbit|ios::failbit);
    out<<n<<" "<<pool.size()<<" "<<threshold<<" "<<cap<<" "<<quota<<"\n";
    for(auto b:pool)out<<b.a<<" "<<b.b<<" "<<b.left<<" "<<b.right<<"\n";
    for(auto& row:distm){
        for(int w:row)out<<w<<" ";
        out<<"\n";
    }
}
ofstream traceFile;
long long splits,closures,shortcuts,complexes,allbytes;
int maxDepth;
void put(int t) {
    require(0<=t && t<65536);
    traceFile.put(char(t&255)); traceFile.put(char(t>>8));allbytes+=2;
}
bool check(const I&a,D&d){
    for(int i=0;i<n;i++){
        d[i][i]=0;
        for(int j=0;j<i;j++){
            int g=distm[a[i]][a[j]];
            if(g>T/2)return false;
            d[i][j]=g-T;d[j][i]=g;
        }
    }
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(j!=i){
        int g=d[j][i];if(g+d[i][j]>0)return false;
        for(int l=0;l<n;l++)d[j][l]=max(d[j][l],g+d[i][l]);
    }
    return true;
}
void closeCycle(const I&a){
    closures++;
    // A single turn is coded by its subset of indices in ascending order.
    for(int i=0;i<n-1;i++){
        I best{},marks{};marks[i]=1<<i;
        for(int j=i+1;j<n;j++){
            best[j]=-1;
            for(int x=i;x<j;x++){
                int w=best[x]+distm[a[x]][a[j]];
                if(w>best[j]){
                    best[j]=w;marks[j]=marks[x]+(1<<j);
                    if(w+distm[a[i]][a[j]]>T){
                        put(32768+marks[j]);return;
                    }
                }
            }
        }
    }
    // General cycle for the exceptional cases with more than one turn.
    complexes++;
    I v{},prev{};prev.fill(-1);int last=-1;
    for(int t=0;t<n;t++){
        last=-1;
        for(int i=0;i<n;i++)for(int j=0;j<n;j++)if(i!=j){
            int w=v[i]+distm[a[i]][a[j]]-T*int(i>j);
            if(w>v[j]){v[j]=w;prev[j]=i;last=j;}
        }
        require(last>=0);
    }
    int z=last;
    for(int i=0;i<n;i++){z=prev[z];require(z>=0);}
    int x=z,sum=0;
    vector<int> list;
    do{
        require(int(list.size())<n);
        list.push_back(x);
        int y=prev[x];require(y>=0);
        sum+=distm[a[y]][a[x]]-T*int(y>x);
        x=y;
    }while(x!=z);
    require(sum>0);
    put(16384+int(list.size()));
    for(int j:list)put(j);
}
struct Update{
    I r{},c{};int gain=0;
};
bool tighten(const I&a,const D&d,int x,int b,Update&z){
    auto &r=z.r,&c=z.c;r=d[x];
    for(int i=0;i<n;i++)c[i]=d[i][x];
    bool any=false;
    for(int i=0;i<n;i++){
        if(i==x)continue;
        int t=distm[a[i]][b];
        int u=t-T*int(i<x),v=t-T*int(i>x);
        if(u>r[i]){r[i]=u;any=true;}
        if(v>c[i]){c[i]=v;any=true;}
        if(r[i]+c[i]>0)return false;
    }
    if(!any)return true;
    for(int i=0;i<n;i++){
        if(i!=x&&r[i]>d[x][i])for(int j=0;j<n;j++)r[j]=max(r[j],r[i]+d[i][j]);
        if(i!=x&&c[i]>d[i][x])for(int j=0;j<n;j++)c[j]=max(c[j],c[i]+d[j][i]);
    }
    for(int i=0;i<n;i++)if(i!=x){
        int v=-r[i]-c[i];
        if(v<0)return false;
        z.gain+=-v-d[x][i]-d[i][x];
    }
    return true;
}
void refine(I a,const D&d,int depth){
    maxDepth=max(depth,maxDepth);
    int best=-1,kill=-1,val=-1;
    Update aa,bb;
    for(int i=0;i<n;i++){
        auto [lo,hi,left,right]=pool[a[i]];
        if(left==a[i])continue;
        Update u,v;
        bool le=tighten(a,d,i,left,u),re=tighten(a,d,i,right,v);
        if(!le&&!re){
            put(i);splits++;a[i]=left;closeCycle(a);a[i]=right;closeCycle(a);return;
        }
        int score=u.gain+v.gain+4*min(u.gain,v.gain);
        auto width=[&](int id){
            auto x=pool[id];
            return int(lower_bound(pts.begin(),pts.end(),x.b)-lower_bound(pts.begin(),pts.end(),x.a));
        };
        int mid=(width(a[i])/2);
        if(!le||!re)score=(u.gain+v.gain)+(le?width(right):width(left))*T/width(a[i]);
        else if(mode&8)score=min(u.gain,v.gain)*6+u.gain+v.gain+T*(2*width(a[i])-abs(2*mid-width(a[i])))/width(a[i])/5;
        int blocked=(!le||!re);
        if(blocked>kill||(blocked==kill&&score>val)){
            best=i;kill=blocked;val=score;aa=u;bb=v;
        }
    }
    if(best<0){
        for(int i=0;i<n;i++)cerr<<pool[a[i]].a<<"-"<<pool[a[i]].b<<" ";
        cerr<<endl;
        throw runtime_error("refinement exhausted");
    }
    put(best);splits++;
    int old=a[best];
    for(int b:{pool[old].left,pool[old].right}){
        Update v;
        bool ok=tighten(a,d,best,b,v);
        a[best]=b;
        if(ok){
            D e{};
            for(int i=0;i<n;i++)for(int j=0;j<n;j++)e[i][j]=max(d[i][j],v.c[i]+v.r[j]);
            refine(a,e,depth+1);
        }else closeCycle(a);
        a[best]=old;
    }
}
int letter(int x){return (x>=274)+(x>=740)+(x>=threshold);}
int rankCode(const I&v,int p=0,bool reverse=false){
    int s=0;
    for(int i=0;i<n;i++)s=s*4+v[(p+(reverse?n-1-i:i))%n];
    return s;
}
bool prune(const I&a){
    I low{},high{};int q=0;
    for(int i=0;i<n;i++){
        low[i]=letter(pool[a[i]].a);high[i]=letter(pool[a[i]].b-1);
        q+=pool[a[i]].a>=1162;
    }
    shortcuts++;
    if(q>quota){put(12);return true;}
    int l=rankCode(low),r=rankCode(high);
    if((l>>(2*n-8))>=upperClass){put(13);return true;}
    if((r>>(2*n-8))<lowerClass){put(14);return true;}
    for(int p=0;p<n;p++)if(rankCode(high,p,false)<l){put(15+32*p);return true;}
    for(int p=0;p<n;p++)if(rankCode(high,p,true)<l){put(15+32*p+512);return true;}
    shortcuts--;return false;
}
void coarse(I&a,int pos,int depth){
    maxDepth=max(maxDepth,depth);
    if(prune(a))return;
    D d{};
    if(!check(a,d)){closeCycle(a);return;}
    if(pos>=n){refine(a,d,depth);return;}
    auto [lo,hi,l,r]=pool[a[pos]];
    require(l!=a[pos]);
    int old=a[pos];
    put(pos);splits++;
    for(int x:{l,r}){
        a[pos]=x;
        bool end=letter(pool[x].a)==letter(pool[x].b-1);
        coarse(a,pos+end,depth+1);
    }
    a[pos]=old;
}
int main(int argc,char**argv){
    if(argc!=5)throw runtime_error("provide case, split mode, grid, output prefix");
    kind=atoi(argv[1]);mode=atoi(argv[2]);string path=argv[3],prefix=argv[4];require(kind==1||kind==2);
    n=10+kind;threshold=n==11?1162:1359;cap=n==11?1774:2269;quota=n==11?3:12;
    if(n==11){cuts[1]=28;cuts[2]=39;cuts[3]=46;}
    else {cuts[1]=31;cuts[2]=44;cuts[3]=64;}
    cuts[4]=256;
    prepare(path);tables(prefix+".tbl");
    for(int k=1;k<=4;k++){
        lowerClass=cuts[k-1];upperClass=cuts[k];
        traceFile.exceptions(ios::badbit|ios::failbit);
        traceFile.open(prefix+to_string(k)+".cert",ios::binary);
        splits=closures=shortcuts=complexes=allbytes=maxDepth=0;I a{};coarse(a,0,0);
        traceFile.close();
        cout<<k<<" bands "<<pool.size()<<" splits "<<splits<<" cycles "<<closures<<" simple leaves "<<shortcuts<<" multiple "<<complexes<<" depth "<<maxDepth<<endl;
        require(splits+1==closures+shortcuts);
    }
}
