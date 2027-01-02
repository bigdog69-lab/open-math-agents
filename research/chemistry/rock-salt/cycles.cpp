// Power tetrahedra for the binary sphere-packing problem, r = sqrt(2)-1.
// Self-contained finite verification.  The accompanying text proves the
// reductions and the signs of the interval estimates.  All accept/reject
// decisions use integers. Floating point only suggests witnesses/roots.
// Build with a C++17 compiler supporting __int128, with overflow checks.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
using std::max;
using std::min;
using std::swap;
using I = int64_t;
using W = __int128;
constexpr I Q = I(1)<<36;
constexpr int A[6]={0,0,1,0,1,2}, B[6]={1,2,2,3,3,3};
constexpr int inc[4][3]={{0,1,3},{0,2,4},{1,2,5},{3,4,5}};
int idx(int i,int j){if(i>j)swap(i,j);return i+j*(j-1)/2;}
[[noreturn]] void fail(const char *s){std::fprintf(stderr,"Failed: %s\n",s);std::exit(1);}
void check(bool x,const char *s){if(!x)fail(s);}
I narrow(W x){
 check(x<=std::numeric_limits<I>::max()&&x>=std::numeric_limits<I>::min(),"range");
 return I(x);
}
I fl(W n,I d){
 check(d>0,"positive divisor");
 return narrow(n/d-(n%d<0));
}
I ce(W n,I d){return -fl(-n,d);}
I md(I a,I b){return fl(W(a)*b,Q);}
I mu(I a,I b){return ce(W(a)*b,Q);}
I dd(I a,I b){return fl(W(a)*Q,b);}
I du(I a,I b){return ce(W(a)*Q,b);}
I rd(I a){
 check(a>=0,"square root domain");
 W n=W(a)*Q;
 double g=std::sqrt(double(n));
 check(g>=0&&g<1.e16,"square root suggestion");
 I v=I(g);
 while(W(v)*v>n)--v;
 while(W(v+1)*(v+1)<=n)++v;
 check(v>=0&&W(v)*v<=n&&W(v+1)*(v+1)>n,"square root");
 return v;
}
I ru(I a){return rd(a)+1;}
constexpr I BIG=1000*Q;
const I r0=rd(2*Q)-Q,r1=r0+1;
const I w0=md(4*r0,r0),w1=mu(4*r1,r1);
const I r3up=mu(mu(r1,r1),r1);
struct Box{I l[6],u[6];};
int typ;  // number of small vertices
bool small(int i){return i>=4-typ;}
I weight(int i,bool up){return small(i)?(up?w1:w0):2*Q;}
I radius(int i,bool up){return small(i)?(up?r1:r0):Q;}

// Upper bound on v^T M v over the entire box, after integral rescaling.
// The scale 1/Q is omitted. A negative result is a separation certificate.
bool separates(const Box& b,const double *v){
 double size=0;
 for(int i=0;i<4;++i){if(!std::isfinite(v[i]))return false;size=max(size,std::abs(v[i]));}
 if(size<=0)return false;
 I p[4],s=0;
 for(int i=0;i<4;++i){
  double x=(v[i]/size)*16777216.;
  if(!(x>=-16777217.&&x<=16777217.))return false;
  p[i]=std::llround(x);s+=p[i];
 }
 W val=0;
 for(int i=0;i<4;++i){I h=p[i]*s;val+=W(h)*weight(i,h>0);}
 for(int e=0;e<6;++e){I h=p[A[e]]*p[B[e]];val-=W(h)*(h>0?b.l[e]:b.u[e]);}
 return val<0;
}

// Pivoted elimination at the midpoint only to look for vectors.
bool impossible(const Box& b){
 double m[4][4]={},v[4][4]={};
 for(int i=0;i<4;++i){m[i][i]=double(weight(i,true))/Q;v[i][i]=1;}
 for(int e=0;e<6;++e){int i=A[e],j=B[e];
  m[i][j]=m[j][i]=(m[i][i]+m[j][j]-double(b.l[e]+b.u[e])/(2*Q))*.5;
 }
 for(int k=0;k<4;++k){
  int p=k;
  for(int i=k;i<4;++i){
   if(m[i][i]<0&&separates(b,v[i]))return true;
   for(int j=k;j<i;++j)if(2*std::abs(m[i][j])>m[i][i]+m[j][j]){
    double x[4];for(int h=0;h<4;++h)x[h]=v[i][h]+(m[i][j]>0?-1:1)*v[j][h];
    if(separates(b,x))return true;
   }
   if(m[i][i]>m[p][p])p=i;
  }
  if(!(m[p][p]>1.e-12))break;
  if(p!=k){swap(m[p],m[k]);for(int i=0;i<4;++i)swap(m[i][k],m[i][p]);swap(v[p],v[k]);}
  for(int i=k+1;i<4;++i){
   double h=m[k][i]/m[k][k];
   for(int j=0;j<4;++j)v[i][j]-=v[k][j]*h;
   for(int j=i;j<4;++j)m[j][i]=m[i][j]=m[i][j]-h*m[k][j];
  }
 }
 return false;
}

// 4 * (6 V)^2, scaled by Q^3.
W det4(const I s[6]){
 I x=s[3],y=s[4],z=s[5],a=x+y-s[0],b=x+z-s[1],c=y+z-s[2];
 return W(4)*x*y*z+W(a)*b*c-W(a)*a*z-W(b)*b*y-W(c)*c*x;
}
// Separate concavity in every squared length permits a corner minimum.
I lowU(const Box& b){
 I s[6];W z=W(4096)*Q*Q*Q;
 for(int k=0;k<64;++k){
  for(int i=0;i<6;++i)s[i]=((k>>i)&1)?b.u[i]:b.l[i];
  z=min(z,det4(s));
  if(z<=0)return 0;
 }
 return rd(narrow(z/(W(4)*Q*Q)));
}

I lowD(const Box& b,const I root[6],int i){
 const int *p=inc[i];
 I ret=md(md(root[p[0]],root[p[1]]),root[p[2]]);
 W sum=0;
 for(int k=0;k<3;++k){
  I a=p[k],d=b.l[p[(k+1)%3]]+b.l[p[(k+2)%3]]-b.u[5-a];
  sum+=W(d)*(root[a]+(d<0));
 }
 return ret+fl(sum,2*Q);
}

// Upper bound atan2(u,d)/u at lower endpoints.  BIG is a failure flag.
// Four half angles followed by the Taylor upper polynomial for atan(x)/x.
I ratio(I u,I d){
 if(u==0)return d>Q/500?du(Q,d):BIG;
 for(int k=0;k<4;++k){
  d+=rd(md(u,u)+md(d,d));
  if(d<=0)return BIG;
 }
 if(d<=Q/50)return BIG;
 I y0=dd(u,d),y1=du(u,d);
 if(y1>Q/3)return BIG;
 I z0=md(y0,y0),z1=mu(y1,y1);
 I v=ce(Q,13);
 for(int j=5;j>=0;--j){
  check(v>=0,"Horner polynomial");
  v=(j%2)?fl(Q,2*j+1)-mu(z1,v):ce(Q,2*j+1)-md(z0,v);
 }
 check(v>=0&&v<=Q+1,"Horner range");
 return du(16*v,d);
}
I density(const Box& b,I u){
 I root[6],total=0;
 for(int e=0;e<6;++e)root[e]=rd(b.l[e]);
 for(int i=0;i<4;++i){
  I x=ratio(u,lowD(b,root,i));
  if(x==BIG)return BIG;
  total+=small(i)?mu(r3up,x):x;
 }
 return 4*total;
}


// Data at the projections of C and D perpendicular to edge AB.
// lo,hi enclose the SQUARED heights, xl,xu their signed axial coordinates.
struct View{
 I lo[2],hi[2],xl[2],xu[2],av[2];
 View(const Box& b,int e,I wlo,I whi){
  I L=rd(wlo),U=ru(whi);
  for(int i=0;i<2;++i){
   int j=(i==0?A:B)[5-e],a=idx(A[e],j),d=idx(B[e],j);
   I dx=b.l[a]-b.u[d],dy=b.u[a]-b.l[d];
   xl[i]=dd(dx,2*(dx>0?U:L));xu[i]=du(dy,2*(dy<0?U:L));
   av[i]=ce(b.u[a]+b.u[d],2);
   lo[i]=fl(b.l[a]+b.l[d],2)-ce(whi,4)-max(mu(xl[i],xl[i]),mu(xu[i],xu[i]));
   I z=max({I(0),xl[i],-xu[i]});
   hi[i]=av[i]-fl(wlo,4)-md(z,z);
  }
 }
 I twiceDotLow(const Box& b,int e)const{
  I z=max({I(0),xl[0]-xu[1],xl[1]-xu[0]});
  return lo[0]+lo[1]+md(z,z)-b.u[5-e];
 }
 I twiceDotHigh(const Box& b,int e)const{
  I z=max(xu[0]-xl[1],xu[1]-xl[0]);
  return hi[0]+hi[1]+mu(z,z)-b.l[5-e];
 }
};


// Edge length limits and ramp peak have denominators 1000,1000,1000,
// respectively; the peak is in squared length. Cosine clip in thousandths.  The mark threshold is
// in thousandths.  The maximum coefficient is in hundred-thousandths.
struct Rule{I low,high,peak,mark,k,clip;};
constexpr Rule pairL={2680,2701,7243,16,746,265};
constexpr Rule pairM={2054,2078,4277,21,1017,96};
I ramp(I s,const Rule& p,bool up){
 I l=p.low*p.low,b=p.peak*1000-l;
 check(p.k>0&&b>0&&p.high*p.high>l&&0<p.mark,"ramp data");
 I a=min(b*Q,max(I(0),1000000*s-l*Q));
 return up?ce(W(p.k)*a,b*100000):fl(W(p.k)*a,b*100000);
}
I longCharge(const Box& b,int e){
 int A0=A[e],B0=B[e];
 if(small(A0))return 0;
 bool mix=small(B0);
 Rule p=mix?pairM:pairL;
 I s0=p.low*p.low*Q,s1=p.high*p.high*Q;
 if(1000000*b.u[e]<s0||1000000*b.l[e]>s1)return 0;
 I bot=max(b.l[e],fl(s0,1000000)),top=min(b.u[e],ce(s1,1000000));
 check(bot<=top && bot>2*Q,"long edge squared");
 I L=rd(bot),U=ru(top);
 View v(b,e,bot,top);
 if(min(v.lo[0],v.lo[1])<=Q/1000)return BIG;
 I d=md(L,rd(md(v.lo[0],v.lo[1])));
 if(d<=0)return BIG;
 I lmin=1000000*b.u[e]>s1?0:ramp(b.l[e],p,false);
 I lmax=ramp(top,p,true);
 I ordinary=du(6*lmax,d);
 // The foot is t of the way from the large endpoint to the second.
 // h^2=2-(s+2-w_B)^2/(4s) is decreasing on both windows.
 I t0=Q/2,t1=Q/2,h2=2*Q-fl(bot,4);
 if(mix){
   t0+=dd(2*Q-w1,2*top);
   t1+=du(2*Q-w0,2*bot);
   I ta=Q/2+dd(2*Q-w1,2*bot);
   h2=2*Q-md(bot,md(ta,ta));
 }
 check(h2>0&&t0>0&&t1<Q,"foot");
 I cut=w0-mu(mu(2*ru(3*Q),r1),ru(h2));
 check(1000*cut>p.mark*Q,"small-neighbor uniqueness");
 bool marked=false,near=false;
 for(int i=0;i<2;++i){
   int j=(i==0?A:B)[5-e];
   if(!small(j))continue;
   I f=b.u[idx(A0,j)]-2*Q, g=b.u[idx(B0,j)]-weight(B0,false);
   I z=mu(Q-t0,max(I(0),f))+mu(t1,max(I(0),g));
   if(1000*z<p.mark*Q)marked=true;
   if(1000*z<2000*cut-p.mark*Q)near=true;
 }
 if(!near)return ordinary;
 // With no certified mark, a near neighbor implies that either
 // all charges vanish or this incidence itself is marked.
 if(!marked)lmin=0;
 I n=mix?v.twiceDotHigh(b,e):-v.twiceDotLow(b,e);
 I den=n<0?mu(U,mu(v.hi[0],v.hi[1])):md(L,md(v.lo[0],v.lo[1]));
 if(den<=Q/100000)return ordinary;
 // Clamp the signed cosine once multiplied by lambda and divided
  // by the positive common volume factor.
  check(p.clip>0&&p.clip<=1000,"clip");
  I m=ce(W(3)*(n<0?lmin:lmax)*n,den);
  I big=mu(U,ru(mu(v.hi[0],v.hi[1])));
  I bottom=ce(-W(6*p.clip)*lmin*Q,1000*big);
  return max(bottom,min(m,ce(W(p.clip)*ordinary,1000)));
}


constexpr I target=8060*Q/10000;
constexpr int classes=8,K=10,M=180*K,T=2*M,rate=8,cap=3500;
int cost[classes][classes][M+1];
bool far(int i){return i>=2;}
constexpr int reach[2]={70*K,54*K};
// For any two successive rays the angular separation dominates the
// difference of support angles. These lower bounds are in tenths of a degree.
constexpr int steps[classes]={0,0,0,0,96,126,160,217};
constexpr int threshold[classes]={0,0,0,54,62,64,66,69};
int separation(int a,int b){
 if(a>b)swap(a,b);
 return b<=a+1?0:steps[b]-steps[a+1];
}
int center[2][T+1],tip[2][classes][T+1],bridge[2][2][T+1],walk[2][T+1];
void walks(){
 FILE* f=std::fopen("Scores.txt","r");
 check(f,"Scores.txt");
 for(int i=0;i<classes;i++)for(int j=i;j<classes;j++){
   int x,y;
   check(std::fscanf(f,"%d%d",&x,&y)==2&&x==i&&y==j,"labels");
   for(int k=0;k<=M;k++){
     int c;check(std::fscanf(f,"%d",&c)==1&&c>=-cap&&c<=cap,"score range");
     check(c>=0||(i==0&&j<=1&&k>60*K),"debit");
     if(far(i)&&far(j))check(c<=k*rate,"slope");
     cost[i][j][k]=cost[j][i][k]=c;
   }
 }
 std::fclose(f);
 // Mode 0 allows all interior rays to take any far label. Mode 1
 // requires every interior ray to be high (label at least three).
 constexpr int big=100000000;
 for(int h=0;h<2;h++){
  int w[M+1];
  for(int k=0;k<=M;k++){
   w[k]=big;
   for(int i=2+h;i<classes;i++)for(int j=i;j<classes;j++)w[k]=min(w[k],cost[i][j][k]);
  }
  center[h][0]=0;
  for(int n=1;n<=T;n++){
   int c=big;
   for(int k=1;k<=min(n,M);k++)c=min(c,w[k]+center[h][n-k]);
   center[h][n]=c;
  }
 }
 // b is the last far label. Index 1 denotes the special case with
 // no high rays. In that case the first and last far labels equal 2.
 for(int a=0;a<2;a++)for(int b=1;b<classes;b++){
  auto u=tip[a][b];
  for(int n=0;n<=T;n++)u[n]=big;
  for(int f=2;f<(b==1?3:classes);f++){
   int m=b==1?0:separation(f,b);
   int g=b==1?0:separation(f,2)+separation(2,b);
   for(int k=0;k<=M;k++)for(int y=m;y+k<=T;y++){
     // If the string goes through label 2 then its span is at least g.
     u[k+y]=min(u[k+y],cost[a][f][k]+center[y<g][y]);
   }
  }
 }
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int n=0;n<=T;n++){
   int c=n<=M?cost[i][j][n]:big;
   for(int b=1;b<(n>=reach[i]+reach[j]?classes:2);b++)
    for(int k=0;k<=min(n,M);k++)
     c=min(c,tip[i][b][n-k]+cost[j][b==1?2:b][k]);
   bridge[i][j][n]=c;
 }
 // Minimum cost from a near large center, alternating positive
 // increments with the closure of the zero increments.
 int toll=bridge[0][1][0];
 check(toll==bridge[1][0][0]&&toll>=0,"zero edges");
 walk[0][0]=0;walk[1][0]=toll;
 for(int n=1;n<=T;n++){
   int b[2]={big,big};
   for(int i=0;i<2;i++)for(int j=0;j<2;j++)
    for(int k=1;k<=n;k++)b[j]=min(b[j],walk[i][n-k]+bridge[i][j][k]);
   for(int j=0;j<2;j++)walk[j][n]=min(b[j],b[1-j]+toll);
 }
 check(walk[0][T]>=0,"angular total");
 // Check the potentials even if the minimizing procedure is changed.
 I count=0;
 for(int i=0;i<2;i++)for(int j=0;j<2;j++)for(int k=0;k<=T;k++)
   for(int x=0;x+k<=T;x++){
    check(walk[j][x+k]-walk[i][x]<=bridge[i][j][k],"angular potential");
    ++count;
   }
 std::printf("Verified %lld potential inequalities. Returning cost %d.\n",
             (long long)count,walk[0][T]);
}
// cosines at tenths of degrees, by Taylor polynomials of orders 16 and
// 18, evaluated on [0,pi/2] and reflected into the other quadrant.
I coslo[M+1],coshi[M+1];
void cosines(){
 const I p=fl(W(314159265358LL)*Q,100000000000LL);
 const I q=ce(W(314159265359LL)*Q,100000000000LL);
 for(int a=0;a<=90*K;++a){
  I x=fl(p*a,M),y=ce(q*a,M);
  I l=md(x,x),u=mu(y,y);
  I low=Q,high=Q;
  for(int k=9;k>=1;--k){
   I d=2*k*(2*k-1);
   check(low>=0&&high>=0,"cosine recursion");
   I t=Q-ce(mu(u,high),d);
   high=k==9?Q:Q-fl(md(l,low),d);
   low=t;
  }
  if(a==90*K)low=high=0;
  if(a==0)low=high=Q;
  coslo[a]=low;coshi[a]=high;
  coslo[M-a]=-high;coshi[M-a]=-low;
 }
}


bool markedEdge;
constexpr I shortFloor=289*Q/400,shortCeil=(289*Q+399)/400;
int ray(const Box& b,int e,int i,const View& v,int k){
 int a=idx(i,A[e]),d=idx(i,B[e]);
 I l=b.l[a]+b.l[d],h=b.u[a]+b.u[d];
 I cut=(small(i)?84:209)*Q;
 int mask=50*l<=cut?(small(i)?2:1):0;
 if(50*h>cut){
   // Compare the support against each cutoff using outward bounds.
   I lo=fl(l-b.u[e],2),hi=ce(h-b.l[e],2);
   if(!small(i)){lo+=w0-2*Q;hi+=w1-2*Q;}
   const I p=rd(v.lo[k]),q=ru(v.hi[k]);
   for(int t=2;t<classes;t++){
     if(t>2 && 50*hi<threshold[t]*p)continue;
     if(t+1<classes && 50*lo>=threshold[t+1]*q)continue;
     mask|=1<<t;
   }
 }
 return mask;
}
int lowerAngle(I co){
 int l=0,h=M+1;
 while(h>l+1){int m=(l+h)/2;if(coslo[m]>=co)l=m;else h=m;}
 return l;
}
int upperAngle(I co){
 int l=-1,h=M;
 while(h>l+1){int m=(l+h)/2;if(coshi[m]<=co)h=m;else l=m;}
 return h;
}
// Maxima for intervals of angular indices. Each layer doubles the length.
int cache[classes][classes][11][M+1];
void tables(){
 for(int i=0;i<classes;i++)for(int j=0;j<classes;j++){
  for(int k=0;k<=M;k++)cache[i][j][0][k]=cost[i][j][k];
  for(int h=1;(1<<h)<=M+1;h++){
   check(h<11,"levels");
   for(int k=0;k+(1<<h)<=M+1;k++)
    cache[i][j][h][k]=max(cache[i][j][h-1][k],cache[i][j][h-1][k+(1<<(h-1))]);
  }
 }
}
int bound(int i,int j,int l,int u){
 check(0<=l&&l<=u&&u<=M,"indices");
 int h=0;
 while((2<<h)<=u-l+1)++h;
 return max(cache[i][j][h][l],cache[i][j][h][u+1-(1<<h)]);
}
// Upper bound on the price at one short edge. All other lengths
// are unchanged, and the number of small centers stays fixed.
int edgePrice(const Box& b,int e){
 View v(b,e,b.l[e],b.u[e]);
 if(min(v.lo[0],v.lo[1])<=Q/10000)return cap;
 I d=rd(md(v.lo[0],v.lo[1])),D=ru(mu(v.hi[0],v.hi[1]));
 if(d<=0)return cap;
 I z=v.twiceDotLow(b,e),Z=v.twiceDotHigh(b,e);
 I co=max(-Q,dd(z,2*(z>=0?D:d))),Co=min(Q,du(Z,2*(Z>0?d:D)));
 int l=lowerAngle(Co),h=upperAngle(co);
 if(l>h)return cap;
 int x=ray(b,e,A[5-e],v,0),y=ray(b,e,B[5-e],v,1);
 check(x&&y,"labels");
 int r= -cap;
 for(int i=0;i<classes;i++)if((x>>i)&1)
  for(int j=0;j<classes;j++)if((y>>j)&1)r=max(r,bound(i,j,l,h));
 return r;
}
bool joint(const Box& b,I dr,I u){
 if(typ<=2)return false;
 int r=0;
 for(int e=5;e>=0;e--)if(small(A[e])&&400*b.l[e]<=289*Q){
    int x=edgePrice(b,e);
    if(400*b.u[e]>289*Q)x=max(0,x);
    r+=x;
  }
  return W(1000000)*dr*u>=W(6*r)*Q*Q;
}

bool shortRule(const Box& b,I dr,I u){
 int n=0;
  for(int e=0;e<6;++e)if(small(A[e]) &&
      (dr>=0?400*b.l[e]<=289*Q:(e==5||400*b.u[e]<=289*Q)))++n;
 check(n>0,"short edge count");
 I L=rd(b.l[5]),U=ru(b.u[5]);
 I val=0;
 if(dr>=0){
  val=fl(W(1000000)*md(dr,u),6*n);
  if(val>=cap*Q)return true;
 }
 View v(b,5,b.l[5],b.u[5]);
 if(min(v.lo[0],v.lo[1])<=Q/10000)return false;
 I d=rd(md(v.lo[0],v.lo[1])),D=ru(mu(v.hi[0],v.hi[1]));
 if(d==0)return false;
 if(dr<0){
  // Upper bound including the sine for sectors close to a straight angle.
  I a=max({I(0),v.twiceDotLow(b,5),-v.twiceDotHigh(b,5)});
  I area2=mu(D,D)-fl(md(a,a),4);
  u=mu(U,ru(max(I(0),area2)));
  val=fl(W(1000000)*md(dr,u),6*n);
  if(val< -cap*Q)return false;
 }
 I z=v.twiceDotLow(b,5),Z=v.twiceDotHigh(b,5);
 I co=max(-Q,dd(z,2*(z>=0?D:d))),Co=min(Q,du(Z,2*(Z>0?d:D)));
 bool linear=false;
 if(dr>=0&&2*co>=-Q){
  I denom=co>=coshi[300]?60:co>=coshi[600]?70:co>=0?90:140;
  linear=W(1000000)*md(dr,md(L,d))>=W(6*n*rate*K)*denom*Q;
 }
 int k0=ray(b,5,0,v,0),k1=ray(b,5,1,v,1);
 int l=lowerAngle(Co),h=upperAngle(co);
 check(0<k0&&0<k1,"sector labels");
 if(l>h)return false;
 for(int i=0;i<classes;++i)if((k0>>i)&1)for(int j=0;j<classes;++j)if((k1>>j)&1){
  if(far(i)&&far(j)&&linear)continue;
  if(val<bound(i,j,l,h)*Q)return joint(b,dr,u);
 }
 return true;
}
bool verified(const Box& b){
 I u=lowU(b),q=density(b,u);
 if(q>=BIG)return false;
 for(int e=0;e<6;++e){
  I term=longCharge(b,e);
  if(term>=BIG)return false;
  q+=term;
 }
 return markedEdge?shortRule(b,target-q,u):q<=target;
}


// Largest-first canonical order, using only permutations preserving radii.
void order(Box& b){
 auto ge=[&](int i,int j){b.u[j]=min(b.u[i],b.u[j]);b.l[i]=max(b.l[i],b.l[j]);};
 if(markedEdge){
  if(typ==3)ge(2,4);
  else{ge(1,2);ge(1,3);ge(1,4);}
  return;
 }
 switch(typ){
 case 0:case 4:
  for(int e=1;e<6;++e)ge(0,e);
  for(int e=2;e<5;++e)ge(1,e);
  break;
 case 1:ge(0,1);ge(1,2);ge(0,1);break;
 case 2:ge(1,2);ge(1,3);ge(1,4);break;
 case 3:ge(2,4);ge(4,5);ge(2,4);break;
 default:fail("type");
 }
}
int deepest;
I nodes,empty,done,base[6];
void run(Box b,int depth){
 order(b);
 for(int i=0;i<6;++i)check(b.l[i]<=b.u[i],"empty ordered box");
 ++nodes;deepest=max(deepest,depth);
 if(impossible(b)){++empty;return;}
 if(verified(b)){++done;return;}
 int e=0;
 for(int i=1;i<6;++i)
  if(W(b.u[i]-b.l[i])*base[e]>W(b.u[e]-b.l[e])*base[i])e=i;
 if(b.u[e]-b.l[e]<2||depth>=200){
  std::fprintf(stderr,"unresolved type %d depth %d\n",typ,depth);
  for(int i=0;i<6;++i)std::fprintf(stderr,"%lld %lld\n",(long long)b.l[i],(long long)b.u[i]);
  fail("cannot split");
 }
 Box c=b;
 b.u[e]=c.l[e]=(b.l[e]+b.u[e])/2;
 run(b,depth+1);run(c,depth+1);
}
int main(){
 walks();cosines();tables();
 for(typ=0;typ<=4;++typ)for(int pass=0;pass<1+(typ>=2);++pass){
  markedEdge=pass;
  Box b;
  for(int e=0;e<6;++e){
   I a=radius(A[e],false)+radius(B[e],false),z=radius(A[e],true)+radius(B[e],true)+2*r1;
   base[e]=b.l[e]=md(a,a);b.u[e]=mu(z,z);
  }
  if(markedEdge)b.u[5]=shortCeil;
  else for(int e=0;e<6;++e)if(small(A[e]))b.l[e]=shortFloor;
  deepest=0;nodes=empty=done=0;
  run(b,0);
  check(nodes==2*(empty+done)-1,"tree accounting");
  std::printf("small=%d pass=%d nodes=%lld PSD cuts=%lld inequality=%lld max depth=%d\n",typ,pass,
       (long long)nodes,(long long)empty,(long long)done,deepest);std::fflush(stdout);
 }
 std::puts("PASS");
}
