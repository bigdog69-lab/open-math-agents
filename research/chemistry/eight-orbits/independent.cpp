// Cubic quotient matrices by diagonal sorting and simultaneous permutations.
// Every distinct signing is tested. No spanning tree choices are made.
// g++ -O3 -std=c++17 independent.cpp -o independent
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <utility>
#include <vector>
using namespace std;

constexpr int N = 8;
using Matrix = array<array<int,N>,N>;
Matrix M{};
array<int,N> remdeg{};
using Pair = pair<int,int>;
set<string> pregraphs, supports;
using Count = long long;
struct Result {
 Count graphs=0, tested=0, singular=0, zeroMinor=0, pass=0;
};
Result totals;
map<int,Result> bySingle;
void require(bool b) { if (!b) { cerr<<"invariant failed\n"; exit(2); } }

// Laplace expansion along the first remaining row. The mask selects available columns.
int expand(int row, unsigned used, int skip) {
 if(!used) return 1;
 if(row==skip) ++row;
 int value=0, sign=1;
 for(int j=0;j<N;++j) if((used>>j)&1u) {
  if(M[row][j]!=0)
    value+=sign*M[row][j]*expand(row+1,used^(1u<<j),skip);
  sign=-sign;
 }
 return value;
}
void screen(Result &r) {
 ++r.tested;
 const unsigned all=(1u<<N)-1;
 if(expand(0,all,-1)!=0)return;
 ++r.singular;
 for(int i=0;i<N;++i)
  if(expand(0,all^(1u<<i),i)==0) {++r.zeroMinor; return;}
 ++r.pass;
 if(r.pass<=1){
  cerr<<"candidate\n";
  for(auto row:M){for(int a:row)cerr<<a<<" "; cerr<<"\n";}
 }
}
void signs(const vector<Pair> &freeEntries, size_t k, Result &r) {
 if(k==freeEntries.size()) { screen(r); return; }
 auto [i,j]=freeEntries[k];
 int a=M[i][j];
 signs(freeEntries,k+1,r);
 M[i][j]=M[j][i]=-a;
 signs(freeEntries,k+1,r);
 M[i][j]=M[j][i]=a;
}
bool connected() {
 array<bool,N> seen{};
 seen[0]=true;
 for(int k=1;k<N;++k)
   for(int i=0;i<N;++i)if(seen[i])
     for(int j=0;j<N;++j)if(M[i][j])seen[j]=true;
 return count(seen.begin(),seen.end(),true)==N;
}
// Equality of these codes is exactly simultaneous permutation equivalence.
// We can fix the order of the labels, which are diagonal values or support degrees.
string code(bool support) {
 array<int,N> label{}, p{};
 for(int i=0;i<N;++i){
  if(support){for(int j=0;j<N;++j)if(j!=i && M[i][j])++label[i];}
  else label[i]=M[i][i];
 }
 iota(p.begin(),p.end(),0);
 sort(p.begin(),p.end(),[&](int i,int j){return make_pair(label[i],i)<make_pair(label[j],j);});
 auto initial=p;
 string best;
 auto visit=[&](auto&& self,int a)->void{
  if(a==N) {
   string t;
   for(int i:p)t+=char('0'+label[i]);
   for(int i=0;i<N;++i)for(int j=0;j<i;++j) {
    int v=M[p[i]][p[j]];
    t+=char('0'+(support?int(v!=0):v));
   }
   if(best.empty()||t<best)best=t;
   return;
  }
  int b=a+1;
  while(b<N && label[initial[b]]==label[initial[a]])++b;
  do{ self(self,b); }while(next_permutation(p.begin()+a,p.begin()+b));
 };
 visit(visit,0);
 return best;
}
void process(){
 if(!connected())return;
 for(int i=0;i<N;++i)require(accumulate(M[i].begin(),M[i].end(),0)==3);
 if(!pregraphs.insert(code(false)).second)return;
 supports.insert(code(true));
 int d=0;
 vector<Pair> entries;
 for(int i=0;i<N;++i) {
  if(M[i][i]==1) ++d;
  if(M[i][i]==2)entries.push_back({i,i});
  for(int j=0;j<i;++j)if(M[i][j])entries.push_back({i,j});
 }
 auto &r=bySingle[d];
 ++r.graphs;
 signs(entries,0,r);
}
void off(int i,int j){
 if(i==N){process();return;}
 if(!remdeg[i]){off(i+1,i+2);return;}
 if(j==N)return;
 int hi=min({2,remdeg[i],remdeg[j]});
 // When unused labels have the same diagonal and previous rows, we
 // may put the larger entry first by interchanging these two labels.
 int lo=0;
 if(j>i+1 && M[j][j]==M[j-1][j-1]){
  bool eq=true;
  for(int r=0;r<i;++r)if(M[r][j]!=M[r][j-1])eq=false;
  if(eq)hi=min(hi,M[i][j-1]);
 }
 for(int v=lo;v<=hi;++v){
  M[i][j]=M[j][i]=v;
  remdeg[i]-=v;remdeg[j]-=v;
  off(i,j+1);
  remdeg[i]+=v;remdeg[j]+=v;
  M[i][j]=M[j][i]=0;
 }
}
void diag(int i,int lo){
 if(i==N){off(0,1);return;}
 for(int a=lo;a<=2;++a){
  M[i][i]=a;remdeg[i]=3-a;
  diag(i+1,a);
 }
}
int main(){
 diag(0,0);
 cout<<"Supports "<<supports.size()<<" quotient matrices "<<pregraphs.size()<<"\n";
 cout<<"single pregraphs signings singular with_zero_minor passing\n";
 for(auto [a,r]:bySingle){
  cout<<a<<" "<<r.graphs<<" "<<r.tested<<" "<<r.singular<<" "<<r.zeroMinor<<" "<<r.pass<<"\n";
  totals.graphs+=r.graphs;totals.tested+=r.tested;totals.singular+=r.singular;
  totals.zeroMinor+=r.zeroMinor;totals.pass+=r.pass;
 }
 cout<<"Total "<<totals.graphs<<" "<<totals.tested<<" "<<totals.singular<<" "<<totals.zeroMinor<<" "<<totals.pass<<"\n";
 require(totals.graphs==534 && supports.size()==194 && totals.pass==0);
}
