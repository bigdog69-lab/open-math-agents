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

// lambda = (363/100000) times clamp((2500 s - 17956)/149,0,1),
// on lengths [67/25,541/200] and zero elsewhere.  Here s is squared length.
constexpr I num=363;
I ramp(I s,bool up){
 I a=min(149*Q,max(I(0),2500*s-17956*Q));
 return up?ce(W(num)*a,14900000):fl(W(num)*a,14900000);
}
I longCharge(const Box& b,int e){
 if(small(B[e])||625*b.u[e]<4489*Q||40000*b.l[e]>292681*Q)return 0;
 I wlo=max(b.l[e],fl(4489*Q,625)),whi=min(b.u[e],ce(292681*Q,40000));
 I L=rd(wlo),U=ru(whi);
 View v(b,e,wlo,whi);
 if(min(v.lo[0],v.lo[1])<=Q/1000)return BIG;
 I d=md(L,rd(md(v.lo[0],v.lo[1])));
 if(d<=0)return BIG;
 I lmin=(40000*b.u[e]>292681*Q)?0:ramp(b.l[e],false),lmax=ramp(whi,true);
 I ordinary=du(6*lmax,d);
 I cut=2*Q+w0-mu(mu(2*ru(3*Q),r1),ru(2*Q-fl(wlo,4)));
 bool marked=(small(A[5-e])&&v.av[0]<cut)||(small(B[5-e])&&v.av[1]<cut);
 if(!marked)return ordinary;
 I n=v.twiceDotLow(b,e);
 I den=n>=0?mu(U,mu(v.hi[0],v.hi[1])):md(L,md(v.lo[0],v.lo[1]));
 if(den<=Q/100000)return ordinary;
 return min(ordinary,ce(-W(3)*(n>=0?lmin:lmax)*n,den));
}

constexpr I target=809*Q/1000;
constexpr int rate=25;
struct Row{int i,j,a,b,c;};
constexpr Row rule[]={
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
constexpr int cap=-3*rule[0].c;
I visits=0;
// Enumerate every potentially adverse walk after rotating to start
// with row zero. The continuous pieces can be deleted at label 2.
void cycles(int i,int lo,int hi,int cost,bool far){
 ++visits;
 if(cost>=cap||lo>360)return;
 if(i==0 && cost<0 && (far||hi>=360))
  check(cost+rate*max(0,360-hi)>=0,"adverse short-edge walk");
 for(Row r:rule)if(r.i==i||r.j==i){
  int j=r.i+r.j-i;
  cycles(j,lo+r.a,hi+r.b,cost+r.c,far||j==2);
 }
}
void walks(){
 for(Row r:rule)check(0<=r.i&&r.i<=r.j&&r.j<=2&&0<r.a+int(r.c>=cap/3)
                        &&0<=r.a&&r.a<=r.b&&r.b<=180&&r.c>=rule[0].c,"rules");
 check(rule[0].i==0&&rule[0].j==0&&rule[0].a>90&&rule[0].c<0,"initial rule");
 for(size_t k=1;k<sizeof(rule)/sizeof(Row);++k)check(rule[k].c>=0,"debit rule");
 cycles(0,rule[0].a,rule[0].b,rule[0].c,false);
 std::printf("Walk calls %lld\n",(long long)visits);
}

// cosines at integer degrees, by Taylor polynomials of orders 16 and
// 18, evaluated on [0,pi/2] and reflected into the other quadrant.
I coslo[181],coshi[181];
void cosines(){
 const I p=fl(W(314159265358LL)*Q,100000000000LL);
 const I q=ce(W(314159265359LL)*Q,100000000000LL);
 for(int a=0;a<=90;++a){
  I x=fl(p*a,180),y=ce(q*a,180);
  I l=md(x,x),u=mu(y,y);
  I low=Q,high=Q;
  for(int k=9;k>=1;--k){
   I d=2*k*(2*k-1);
   check(low>=0&&high>=0,"cosine recursion");
   I t=Q-ce(mu(u,high),d);
   high=k==9?Q:Q-fl(md(l,low),d);
   low=t;
  }
  if(a==90)low=high=0;
  if(a==0)low=high=Q;
  coslo[a]=low;coshi[a]=high;
  coslo[180-a]=-high;coshi[180-a]=-low;
 }
}


bool markedEdge;
constexpr I shortFloor=289*Q/400,shortCeil=(289*Q+399)/400;
// mask of possible classes of a ray, using the mean squared distance
// from its center to the endpoints 2,3 of the short edge
int labels(const Box& b,int i){
 int a=idx(i,2),d=idx(i,3);
 I cutoff=(small(i)?84:213)*2*Q;
 int mask=0;
 if(100*(b.l[a]+b.l[d])<=cutoff)mask|=small(i)?2:1;
 if(100*(b.u[a]+b.u[d])>cutoff)mask|=4;
 return mask;
}
bool shortRule(const Box& b,I dr,I u){
 int n=0;  // upper bound on number of edges sharing the surplus
 for(int e=0;e<6;++e)if(small(A[e])&&400*b.l[e]<=289*Q)++n;
 check(n>0,"short edge count");
 I L=rd(b.l[5]),U=ru(b.u[5]);
 View v(b,5,b.l[5],b.u[5]);
 I val=0;
 if(dr>=0){
  val=fl(W(1000000)*md(dr,u),6*n);
  if(val>=cap*Q)return true;
 }else if(typ!=2)return false;
 if(min(v.lo[0],v.lo[1])<=Q/10000)return false;
 I d=rd(md(v.lo[0],v.lo[1])),D=ru(mu(v.hi[0],v.hi[1]));
 if(d==0)return false;
 if(dr<0){
  // 6V = length times the product of heights times sin(theta)
  check(n==1,"one short edge");
  val=fl(W(1000000)*md(dr,mu(U,D)),6);
  if(val<rule[0].c*Q)return false;
 }
 I z=v.twiceDotLow(b,5),Z=v.twiceDotHigh(b,5);
 I co=max(-Q,dd(z,2*(z>=0?D:d))),Co=min(Q,du(Z,2*(Z>0?d:D)));
 bool linear=false;
 if(dr>=0&&2*co>=-Q){
  I denom=co>=0?90:140;
  linear=W(1000000)*md(dr,md(L,d))>=W(6*n*rate)*denom*Q;
 }
 int k0=labels(b,0),k1=labels(b,1);
 for(int i=0;i<3;++i)if((k0>>i)&1)for(int j=0;j<3;++j)if((k1>>j)&1){
  if(i==2&&j==2&&linear)continue;
  bool ok=false;
  for(Row r:rule)if(r.i==min(i,j)&&r.j==max(i,j)&&val>=r.c*Q
                    &&Co<=coslo[r.a]&&co>=coshi[r.b]){ok=true;break;}
  if(!ok)return false;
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
 walks();cosines();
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
