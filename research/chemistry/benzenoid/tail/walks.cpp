#include <array>
#include <cassert>
#include <cstdlib>
#include <algorithm>
#include <iostream>
#include <cstdint>
using namespace std;
using Count=uint64_t;
static constexpr int cap=36;
static constexpr int side=2*cap+1;
Count countW[cap+1][cap*cap+1]{};
int matrixA[side][side]{};
int visits[side]{};
static constexpr int dx[3]{0,-1,0}, dy[3]{0,0,-1};
int sideBound(int a,int b){return max({abs(a),abs(b),abs(a+b)});}
int winding(int len){
 int area=0;
 for(int y=cap-len/2;y<=cap+len/2;++y)if(visits[y]){
  int flow=0;
  for(int x=cap+len/2;x>=cap-len/2;--x){
   flow+=matrixA[y][x];
   area+=abs(flow);
  }
  assert(!flow);
 }
 assert(area<=len*len);
 return area;
}
void expand(int stop,int a,int b,int last,int len){
 if(len>=6&&len%4==0&&!a&&!b&&last!=0)++countW[len][winding(len)];
 if(len==stop)return;
 if(!(len%2)&&2*sideBound(a,b)>stop-len)return;
 for(int i=0;i<3;++i)if(i!=last){
  int sign=len%2?-1:1;
  int x=a+sign*dx[i], y=b+sign*dy[i],row=max(b,y)+cap;
  if(i==2){++visits[row];matrixA[row][a+cap]+=sign;}
  expand(stop,x,y,i,len+1);
  if(i==2){--visits[row];matrixA[row][a+cap]-=sign;}
 }
}
int main(int argc,char**argv){
 int end=argc==2?atoi(argv[1]):24;
 assert(end>=12&&end<=cap&&end%4==0);
 // Start with a type-0 edge from the first colour, so the next vertex
 // is in the same integer cell. Six symmetry choices for this edge.
 expand(end,0,0,0,1);
 for(int l=8;l<=end;l+=4){
  Count n=0,m=0,top=0;
  for(int i=0;i<=l*l;i++)if(countW[l][i]){
   n+=6*countW[l][i];
   m+=6*countW[l][i]*i*i;
   top=i;
  }
  cout<<l<<" "<<n<<" "<<m<<" "<<top<<endl;
 }
}
