// Stand-alone audit.  Needs GMP + MPFR. It does not include the main
// verifier. The only shared input with that verifier is the angle table.
// The audit uses no symmetry restrictions on the six lengths.
#include <mpfr.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <set>
using namespace std;
[[noreturn]] void fail(const char *s){fprintf(stderr,"audit failure: %s\n",s);exit(1);}
void insist(bool t){if(!t)fail("invariant");}
using Z=int64_t;
using ZZ=__int128;
constexpr Z scale=Z(1)<<33;
constexpr auto down=MPFR_RNDD,up=MPFR_RNDU;
struct R{
 mpfr_t f;
 R(){mpfr_init2(f,64);}
 R(Z x):R(){mpfr_set_si(f,x,MPFR_RNDN);}
 R(const R& x):R(){mpfr_set(f,x.f,MPFR_RNDN);}
 ~R(){mpfr_clear(f);}
 R& operator=(const R& x){mpfr_set(f,x.f,MPFR_RNDN);return *this;}
};
bool operator<(const R& x,const R& y){return mpfr_less_p(x.f,y.f);}
bool operator<=(const R& x,const R& y){return mpfr_lessequal_p(x.f,y.f);}
#define BIN(name,fn,round) R name(const R& x,const R& y){R z;mpfr_##fn(z.f,x.f,y.f,round);return z;}
BIN(operator+,add,down)
BIN(operator-,sub,down)
BIN(operator*,mul,down)
BIN(operator/,div,down)
BIN(plusUp,add,up)
BIN(minusUp,sub,up)
BIN(timesUp,mul,up)
BIN(divUp,div,up)
BIN(angleUp,atan2,up)
#undef BIN
R root(const R& x){R z;mpfr_sqrt(z.f,x.f,down);return z;}
R rootUp(const R& x){R z;mpfr_sqrt(z.f,x.f,up);return z;}
R fixed(Z v){R z(v);mpfr_div_2ui(z.f,z.f,33,MPFR_RNDN);return z;}
struct J{
 R l,h;
 J():l(0),h(0){}
 J(Z x):l(x),h(x){}
 J(const R& a,const R& b):l(a),h(b){}
};
J operator+(const J& x,const J& y){return {x.l+y.l,plusUp(x.h,y.h)};}
J operator-(const J& x,const J& y){return {x.l-y.h,minusUp(x.h,y.l)};}
J operator*(const J& x,const J& y){
 if(0<=x.l&&0<=y.l)return {x.l*y.l,timesUp(x.h,y.h)};
 return {min({x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h}),
         max({timesUp(x.h,y.h),timesUp(x.l,y.h),timesUp(x.h,y.l),timesUp(x.l,y.l)})};
}
J operator/(const J& x,const J& y){
 insist(0<y.l);
 return {x.l/(x.l<0?y.l:y.h),divUp(x.h,x.h<0?y.h:y.l)};
}
J rt(const J& x){insist(0<=x.l);return {root(x.l),rootUp(x.h)};}
J sq(const J& x){
 if(0<=x.l)return {x.l*x.l,timesUp(x.h,x.h)};
 if(x.h<=0)return {x.h*x.h,timesUp(x.l,x.l)};
 return {0,max(timesUp(x.h,x.h),timesUp(x.l,x.l))};
}
const J r=rt(2)-1,ws=4*sq(r),r3=sq(r)*r;
const R goal=R(809)/1000;
struct Band{int x,y,a,b,w;};
const vector<Band> bands={
 {0,0,95,96,-375},
 {0,0,150,163,0},
 {0,1,79,81,100},
 {0,1,75,85,450},
 {0,2,59,62,155},
 {0,2,72,75,170},
 {0,2,54,78,485},
 {0,2,139,163,160},
 {1,1,58,152,210},
 {1,2,34,106,175},
 {2,2,16,135,445},
 {0,0,90,101,620},
 {0,1,40,180,750},
 {0,2,40,170,750},
 {0,0,83,163,750},
 {1,1,32,145,510},
 {1,2,29,154,510},
 {2,2,29,160,445},
 {0,0,94,98,285},
 {0,1,78,83,310},
 {1,2,0,180,750},
 {1,1,0,180,750},
 {2,2,0,180,750},
 {1,2,33,145,325},
 {0,1,130,159,225},
};
constexpr int costCap=1125;
R loCos[181],hiCos[181];
void configure(){
 insist(sizeof(long)>=8);
 R p,q;
 mpfr_const_pi(p.f,down);mpfr_const_pi(q.f,up);
 for(int i=0;i<=180;++i){
  J a=J(p,q)*i/180;
  mpfr_cos(loCos[i].f,a.h.f,down);mpfr_cos(hiCos[i].f,a.l.f,up);
 }
 loCos[0]=hiCos[0]=1;loCos[180]=hiCos[180]=-1;loCos[90]=hiCos[90]=0;
 // Independent discrete test via state closure.  Use the label,
 // capped interval totals, cost and far flag.
 using State=array<int,5>;
 set<State> known;
 vector<State> todo;
 for(auto b:bands){
  insist(0<=b.a&&b.a<=b.b&&b.b<=180);
  if(b.w<0){
   insist(b.x==0&&b.y==0&&b.a>90&&b.w>=-costCap/3);
   todo.push_back({0,b.a,b.b,b.w,0});
  }
 }
 while(!todo.empty()){
  auto state=todo.back();todo.pop_back();
  if(!known.insert(state).second)continue;
  auto [j,l,h,w,f]=state;
  if(j==0&&w<0)insist(f? w+25*(360-h)>=0 : h<360);
  for(auto v:bands)if(v.x==j||v.y==j){
   int k=v.x+v.y-j;
   if(w+v.w<costCap&&l+v.a<=360)todo.push_back({k,l+v.a,min(360,h+v.b),w+v.w,f||k==2});
  }
 }
 printf("Reachable states: %zu\n",known.size());fflush(stdout);
}
// Lexicographic edges AB AC AD BC BD CD (different from main checker)
constexpr int a[6]={0,0,0,1,1,2},b[6]={1,2,3,2,3,3};
int edge(int i,int j){return i>j?edge(j,i):((i==0?0:i==1?2:3)+j-1);}
struct Box{Z l[6],h[6];};
int kSmall,passNo;
bool isS(int i){return i>=4-kSmall;}
Z wl,wh;
bool cut(const Box& t){
 // Search with plane rotations. Only the subsequent exact comparison
 // can discard the box.
 double g[4][4]={},v[4][4]={};
 for(int i=0;i<4;++i){g[i][i]=isS(i)?double(wl+wh)/(2*scale):2;v[i][i]=1;}
 for(int e=0;e<6;++e){
  int i=a[e],j=b[e];g[i][j]=g[j][i]=(g[i][i]+g[j][j]-double(t.l[e]+t.h[e])/(2*scale))/2;
 }
 for(int sweep=0;sweep<5;++sweep){
  for(int i=0;i<4;++i)for(int j=0;j<i;++j){
   if(abs(g[i][j])<1.e-13)continue;
   double tau=(g[j][j]-g[i][i])/(2*g[i][j]);
   double q=copysign(1.,tau)/(abs(tau)+sqrt(1+tau*tau)),c=1/sqrt(1+q*q),s=q*c;
   auto rot=[&](double& x,double& y){double u=x*c-y*s;y=x*s+y*c;x=u;};
   for(int l=0;l<4;++l){rot(g[i][l],g[j][l]);rot(v[i][l],v[j][l]);}
   for(int l=0;l<4;++l)rot(g[l][i],g[l][j]);
  }
 }
 for(int i=0;i<4;++i)if(g[i][i]<0){
  Z h[4];
  for(int j=0;j<4;++j){insist(abs(v[i][j])<2);h[j]=llround(v[i][j]*100000000);}
  ZZ q=0;
  for(int j=0;j<4;++j)q+=ZZ(h[j])*h[j]*(isS(j)?wh:2*scale);
  for(int e=0;e<6;++e){
   int m=a[e],n=b[e];Z z=h[m]*h[n];
   q+=ZZ(z)*((isS(m)?(z<0?wl:wh):2*scale)+(isS(n)?(z<0?wl:wh):2*scale)-(z<0?t.h[e]:t.l[e]));
  }
  if(q<0)return true;
 }
 return false;
}
// Tartaglia formula at vertex A, where AB,AC,AD have indices 0,1,2.
R lower(const Box& t){
 ZZ best=ZZ(100000)*scale*scale*scale;
 for(int k=0;k<64;++k){
  Z s[6];
  for(int i=0;i<6;++i)s[i]=((k>>i)&1)?t.h[i]:t.l[i];
  Z x[3]={s[1]+s[2]-s[5],s[0]+s[2]-s[4],s[0]+s[1]-s[3]};
  ZZ d=ZZ(4)*s[0]*s[1]*s[2]+ZZ(x[0])*x[1]*x[2];
  for(int i=0;i<3;++i)d-=ZZ(s[i])*x[i]*x[i];
  if(d<=0)return R(0);
  best=min(best,d);
 }
 return root(fixed(Z(best/(ZZ(4)*scale*scale))));
}
R occupied(const Box& t,const R& u){
 R low[6],high[6],opp[6],g=0;
 for(int e=0;e<6;++e){
  low[e]=root(fixed(t.l[e]));high[e]=rootUp(fixed(t.l[e]));opp[e]=fixed(t.h[5-e]);
 }
 for(int i=0;i<4;++i){
  int j=edge(i,(i+1)%4),k=edge(i,(i+2)%4),l=edge(i,(i+3)%4);
  R d=(low[j]+low[k])*(low[k]+low[l])*(low[l]+low[j]);
  for(int p:{j,k,l})d=d-timesUp(high[p],opp[p]);
  d=d/2;
  R f;
  if(0<u)f=divUp(angleUp(u,d),u);
  else if(0<d)f=divUp(R(1),d);
  else return 100;
  g=plusUp(g,isS(i)?timesUp(r3.h,f):f);
 }
 return timesUp(R(4),g);
}
struct Shape{
 J len,height[2],axis[2],mean[2],product,twice;
 bool good=false;
 Shape(const J s[6],int e){
  len=rt(s[e]);
  for(int i=0;i<2;++i){
   int j=i==0?a[5-e]:b[5-e];
   J x=s[edge(a[e],j)],y=s[edge(b[e],j)];
   mean[i]=(x+y)/2;axis[i]=(x-y)/(2*len);
   height[i]=mean[i]-s[e]/4-sq(axis[i]);
   if(height[i].l<=0)return;
  }
  product=rt(height[0]*height[1]);
  twice=height[0]+height[1]+sq(axis[1]-axis[0])-s[5-e];
  good=true;
 }
};
J window=J(R(4489)/625,divUp(R(292681),40000));
R longTerm(J s[6],int e){
 J w=s[e];
 if(w.h<window.l||window.h<w.l)return 0;
 s[e]={max(w.l,window.l),min(w.h,window.h)};
 Shape v(s,e);
 if(!v.good){s[e]=w;return 100;}
 J lambda=(2500*s[e]-17956)/149;
 lambda.h=min(R(1),max(R(0),lambda.h));
 lambda.l=min(R(1),max(R(0),lambda.l));
 // Test for cutoff using exact multiplication by a small integer
 // (the endpoint here is 33-bit fixed-point).
 if(292681<timesUp(w.h,R(40000)))lambda.l=0;
 lambda=lambda*363/100000;
 R cost=(6*lambda/(v.len*v.product)).h;
 J cut=2+ws-2*rt(3)*r*rt(2-s[e]/4);
 if((isS(a[5-e])&&v.mean[0].h<cut.l)||(isS(b[5-e])&&v.mean[1].h<cut.l))
  cost=min(cost,(-3*lambda*v.twice/(v.len*v.height[0]*v.height[1])).h);
 s[e]=w;
 return cost;
}
vector<int> classes(int k,const J& m){
 R l=m.l*100,u=timesUp(m.h,100),c=isS(k)?84:213;
 vector<int> result;
 if(l<=c)result.push_back(isS(k)?1:0);
 if(c<u)result.push_back(2);
 return result;
}
bool ok(const Box& t){
 R u=lower(t),occ=occupied(t,u);
 if(50<=occ)return false;  // this includes the failure flag 100
 R delta=goal-occ;
 J s[6];for(int i=0;i<6;++i)s[i]={fixed(t.l[i]),fixed(t.h[i])};
 for(int e=0;e<6;++e)if(!isS(b[e])){
  R z=longTerm(s,e);
  if(50<=z)return false;
  delta=delta-z;
 }
 if(passNo==0)return 0<=delta;
 int m=0;
 for(int e=0;e<6;++e)if(isS(a[e])&&400*t.l[e]<=289*scale)++m;
 insist(m>0);
 R val=delta*u*1000000/(6*m);
 if(0<=delta&&costCap<=val)return true;
 Shape v(s,5);if(!v.good)return false;
 J area=v.len*v.product;
 if(delta<0){
  if(kSmall!=2||m!=1)return false;
  val=delta*area.h*1000000/6;
  if(val<-375)return false;
 }
 J co=v.twice/(2*v.product);
 R z=max(R(-1),co.l),Z1=min(R(1),co.h);
 bool regular=false;
 if(0<=delta&&R(-1)/2<=z){
  R minRate=delta*area.l*1000000/(6*m);
  regular=(0<=z?90:140)*25<=minRate;
 }
 for(int i:classes(0,v.mean[0]))for(int j:classes(1,v.mean[1])){
  if(i==2&&j==2&&regular)continue;
  bool hit=false;
  for(auto b:bands)if(min(i,j)==b.x&&max(i,j)==b.y&&
            b.w<=val&&Z1<=loCos[b.a]&&hiCos[b.b]<=z){hit=true;break;}
  if(!hit)return false;
 }
 return true;
}
Z nodes,sep;
int deep;
void search(Box t,int depth){
 ++nodes;deep=max(deep,depth);
 if(cut(t)){++sep;return;}
 if(ok(t))return;
 int e=-1;
 Z size=-1;
 for(int i=5;i>=0;--i){
  Z width=t.h[i]-t.l[i];
  Z score=width*(isS(a[i])?12:isS(b[i])?4:2);
  if(score>size){size=score;e=i;}
 }
 if(depth>215||t.h[e]-t.l[e]<=1){
  for(int i=0;i<6;++i)fprintf(stderr,"%.10f %.10f\n",double(t.l[i])/scale,double(t.h[i])/scale);
  fail("inconclusive box");
 }
 Box u=t;t.h[e]=u.l[e]=(t.l[e]+t.h[e])/2;
 search(t,depth+1);search(u,depth+1);
}
Z dn(R v){return mpfr_get_si((v*scale).f,down);}
Z higher(R v){return mpfr_get_si(timesUp(v,scale).f,up);}
int main(){
 configure();
 wl=dn(ws.l);wh=higher(ws.h);
 for(kSmall=0;kSmall<=4;++kSmall)for(passNo=0;passNo<1+(kSmall>=2);++passNo){
  Box t;
  for(int e=0;e<6;++e){
   J q=(isS(a[e])?r:J(1))+(isS(b[e])?r:J(1));
   t.l[e]=dn(sq(q).l);t.h[e]=higher(sq(q+2*r).h);
   if(!passNo&&isS(a[e]))t.l[e]=dn(R(289)/400);
  }
  if(passNo)t.h[5]=higher(divUp(289,400));
  deep=0;sep=nodes=0;search(t,0);
  printf("small %d pass %d: %ld boxes, %ld separated, depth %d\n",kSmall,passNo,long(nodes),long(sep),deep);
  fflush(stdout);
 }
 printf("PASS (MPFR %s)\n",mpfr_get_version());
}
