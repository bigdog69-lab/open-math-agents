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
const R goal=R(8060)/10000;
constexpr int costCap=3500,N=8,D=1800;
int bands[N][N][D+1];
R loCos[D+1],hiCos[D+1];
bool distant(int j){return j>=2;}
void configure(){
 insist(sizeof(long)>=8);
 R p,q;
 mpfr_const_pi(p.f,down);mpfr_const_pi(q.f,up);
 for(int i=1;i<D;++i){
  J theta=J(p,q)*i/D;
  mpfr_cos(loCos[i].f,theta.h.f,down);mpfr_cos(hiCos[i].f,theta.l.f,up);
 }
 loCos[0]=hiCos[0]=1;loCos[D]=hiCos[D]=-1;loCos[D/2]=hiCos[D/2]=0;
 FILE* f=fopen("Scores.txt","r");insist(f!=nullptr);

 for(int i=0;i<N;i++)for(int j=i;j<N;j++){
   int u,v;insist(fscanf(f,"%d%d",&u,&v)==2&&u==i&&v==j);
   for(int a=0;a<=D;a++){
    int b;insist(fscanf(f,"%d",&b)==1&&abs(b)<=costCap);
    if(b<0)insist(i==0&&j<=1&&a>600);
    if(distant(i)&&distant(j))insist(b<=8*a);
    bands[i][j][a]=bands[j][i][a]=b;
   }

 }
 fclose(f);
 // Convolve the two exterior sectors of a near-to-near excursion
 // first. We keep the two endpoint labels, then add the interior cost.
 constexpr int inf=20000000,totalAngle=2*D;
 int gap[2]={700,540};
 static int ex[2][2][totalAngle+1];
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<=totalAngle;k++)
  ex[i][j][k]=k<=D?bands[i][j][k]:inf;
 int inner[2][totalAngle+1];
 for(int mode=0;mode<2;mode++){
   inner[mode][0]=0;
   for(int k=1;k<=totalAngle;k++)inner[mode][k]=inf;
   for(int d=1;d<=D;d++){
     int v=inf;
     for(int i=mode+2;i<N;i++)for(int j=mode+2;j<N;j++)v=min(v,bands[i][j][d]);
     insist(0<=v&&v<=costCap);
     for(int k=d;k<=totalAngle;k++)
       inner[mode][k]=min(inner[mode][k],v+inner[mode][k-d]);
   }
 }
 // Verify the derivative estimates in tenths of a degree for each
 // 0.01 unit of support. A rational upper bound for pi suffices.
 const int cut0[7]={0,0,0,540,620,640,660};
 const int units[7]={0,0,0,12,15,17,19};
 auto gapBound=[&](int i,int j){
   int t=0;
   for(int k=min(i,j)+1;k<max(i,j);k++){
     int from=cut0[k],to=k==6?690:cut0[k+1];
     Z z=Z(22)*units[k];
     insist(z*z*(718*718-from*from)<Z(18000*7)*(18000*7));
     t+=units[k]*((to-from)/10);
   }
   return t;
 };
 for(int a=0;a<2;a++)for(int b=0;b<2;b++){
  for(int first=2;first<N;first++)for(int last=2;last<N;last++){
   int outer[totalAngle+1];
   fill(outer,outer+totalAngle+1,inf);
   for(int x=0;x<=D;x++){
     int w=bands[a][first][x];
     for(int z=0;z<=D;z++)
        outer[x+z]=min(outer[x+z],w+bands[last][b][z]);
   }
   int start=(first==2&&last==2)?0:gap[a]+gap[b];
   int through=gapBound(2,first)+gapBound(last,2);
   for(int y=gapBound(first,last);y<=totalAngle;y++){
     int c=inner[y<through][y];
     for(int u=max(0,start-y);u+y<=totalAngle;u++){
       ex[a][b][y+u]=min(ex[a][b][y+u],c+outer[u]);
     }
   }
  }
 }
 // Join successive excursions.  The two directions have identical cost.
 for(int i=0;i<=1;i++)for(int j=0;j<=1;j++){
   insist(ex[i][j][0]>=0);
   for(int k=0;k<=totalAngle;k++)insist(ex[i][j][k]==ex[j][i][k]);
 }
 int best[totalAngle+1][2];
 for(auto& row:best)row[0]=row[1]=inf;
 best[0][0]=0;
 for(int x=0;x<=totalAngle;x++){
  for(int j:{0,1})best[x][j]=min(best[x][j],best[x][1-j]+ex[1-j][j][0]);
  for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=1;k+x<=totalAngle;k++)
    best[x+k][j]=min(best[x+k][j],best[x][i]+ex[i][j][k]);
 }
 insist(best[totalAngle][0]>=0);
 printf("Minimum returning score %d\n",best[totalAngle][0]);fflush(stdout);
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
R longTerm(J s[6],int e){
 J in=s[e];
 bool mix=isS(b[e]);
 int l=mix?2054:2680,h=mix?2078:2701,peak=mix?4277:7243;
 J mark=J(mix?21:16)/1000;
 J low=sq(J(l)/1000),high=sq(J(h)/1000);
 if(in.h<low.l||high.h<in.l)return 0;
 s[e]={max(in.l,low.l),min(in.h,high.h)};
 Shape v(s,e);
 if(!v.good){s[e]=in;return 100;}
 J lambda=(s[e]-low)/(J(peak)/1000-low);
 lambda.h=min(R(1),max(R(0),lambda.h));
 lambda.l=min(R(1),max(R(0),lambda.l));
 if(high.l<in.h)lambda.l=0;
 lambda=lambda*(mix?1017:746)/100000;
 R cost=(6*lambda/(v.len*v.product)).h;
 J w=mix?ws:J(2);
 J t=(s[e]+2-w)/(2*s[e]);
 J z(s[e].l,s[e].l);
 J hh=2-sq(z+2-w)/(4*z);
 J cut=ws-2*rt(3)*r*rt(hh);
 insist(mark.h<cut.l);
 bool maybe=false,sure=false;
 for(int j:{a[5-e],b[5-e]})if(isS(j)){
  J m=(1-t)*(s[edge(a[e],j)]-2)+t*(s[edge(b[e],j)]-w);
  if(m.h<mark.l)sure=true;
  if((m+mark).h<(2*cut).l)maybe=true;
 }
 if(maybe){
  if(!sure)lambda.l=0;
  J factor=(mix?1:-1)*v.twice/(2*v.product);
  J clip=J(mix?96:265)/1000;
  factor.l=min(clip.l,max(R(0)-clip.h,factor.l));
  factor.h=min(clip.h,max(R(0)-clip.l,factor.h));
  J term=6*lambda*factor/(v.len*v.product);
  cost=min(cost,term.h);
 }
 s[e]=in;
 return cost;
}
vector<int> classes(int k,const Shape& v,int i,const J& edgeSquare){
 const J& m=v.mean[i];
 R l=m.l*100,u=timesUp(m.h,100);
 R bound=isS(k)?84:209;
 vector<int> result;
 if(l<=bound)result.push_back(isS(k)?1:0);
 if(bound<u){
   J w=isS(k)?ws:J(2);
   J support=(m-edgeSquare/2+ws-w)/(2*rt(v.height[i]));
   J test=100*support;
   int edge[]={0,0,0,54,62,64,66,69};
   for(int t=2;t<N;t++){
     if(t>2 && test.h<edge[t])continue;
     if(t+1<N && edge[t+1]<=test.l)continue;
     result.push_back(t);
   }
 }
 insist(!result.empty());
 return result;
}
int price(J s[6],int e){
 Shape v(s,e);
 if(!v.good)return costCap;
 J co=v.twice/(2*v.product);
 int lo=0,hi=D;
 for(int jump=1024;jump>0;jump>>=1){
  if(lo+jump<=D&&co.h<=loCos[lo+jump])lo+=jump;
  if(hi>=jump&&hiCos[hi-jump]<=co.l)hi-=jump;
 }
 if(hi<lo)return costCap;
 int high= -costCap;
 for(int i:classes(a[5-e],v,0,s[e]))for(int j:classes(b[5-e],v,1,s[e]))
  for(int k=lo;k<=hi;k++)high=max(high,bands[i][j][k]);
 return high;
}
bool total(const Box& t,J s[6],R budget){
 if(kSmall<3)return false;
 int sum=0;
 for(int e=0;e<6;e++)if(isS(a[e])&&400*t.l[e]<=289*scale){
   int x=price(s,e);
   if(289*scale<400*t.h[e])x=max(x,0);
   sum+=x;
 }
 return sum<=budget;
}

bool ok(const Box& t){
 R u=lower(t),occ=occupied(t,u);
 if(50<=occ)return false;  // this includes the failure flag 100
 R delta=goal-occ;
 J s[6];for(int i=0;i<6;++i)s[i]={fixed(t.l[i]),fixed(t.h[i])};
 for(int e=0;e<6;++e)if(!isS(a[e])){
  R z=longTerm(s,e);
  if(50<=z)return false;
  delta=delta-z;
 }
 if(passNo==0)return 0<=delta;
 int m=0;
 for(int e=0;e<6;++e)if(isS(a[e]) &&
    (0<=delta ? 400*t.l[e]<=289*scale : (e==5||400*t.h[e]<=289*scale)))++m;
 insist(m>0);
 R val=delta*u*1000000/(6*m);
 if(0<=delta&&costCap<=val)return true;
 Shape v(s,5);if(!v.good)return false;
 J area=v.len*v.product;
 if(delta<0){
  R f=minusUp(sq(v.product).h,(sq(v.twice)/4).l);
  u=timesUp(v.len.h,rootUp(max(R(0),f)));
  val=delta*u*1000000/(6*m);
  if(val< -costCap)return false;
 }
 J co=v.twice/(2*v.product);
 R z=max(R(-1),co.l),Z1=min(R(1),co.h);
 bool regular=false;
 if(0<=delta&&R(-1)/2<=z){
  R minRate=delta*area.l*1000000/(6*m);
  regular=(hiCos[300]<=z?60:hiCos[600]<=z?70:0<=z?90:140)*80<=minRate;
 }
 int lo=0,hi=D;
 if(hiCos[900]<=z)hi=900;
 if(Z1<=loCos[900])lo=900;
 int end=hi;
 for(int step=1024;step;step/=2){
   if(lo+step<=end&&Z1<=loCos[lo+step])lo+=step;
   if(hi-step>=0&&hiCos[hi-step]<=z)hi-=step;
 }
 if(hi<lo)return false;
 for(int i:classes(0,v,0,s[5]))for(int j:classes(1,v,1,s[5])){
  if(distant(i)&&distant(j)&&regular)continue;
  for(int d=lo;d<=hi;d++)if(val<bands[i][j][d])return total(t,s,delta*u*1000000/6);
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
