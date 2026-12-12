#include <algorithm>
#include <array>
#include <iostream>
#include <sstream>
#include <fstream>
#include <vector>
#include <cassert>
#include <set>
#include <map>
using namespace std;
using M=unsigned;
const M U=(1<<17)-1, F=(1<<24)-1;
int pc(M m){return __builtin_popcount(m);}
int low(M x){return __builtin_ctz(x);}
M graph[7][17]; vector<M> ind[7];
M row[7],z[128],binN[24];int gi;
struct Cl{M m,s,j;int k;};
vector<Cl> pos,neg;
vector<vector<M>> groups[7]={
{{15,74,104,316,389,448,578,660,840,896,2824,5385,9236,10758,16416,16664,19459,20736,32804,40964,65572,67330},
{7,216,493,1924,4384,65602},{33796}},{{2275}},{{8964}},{{}},{{17408}},{{}},{{}}};
void load(){
 ifstream in("seventeen.txt");
 for(int g=0;g<7;++g){
  for(M& t:graph[g])in>>t;
  for(M m=0;m<=U;m++){
    bool ok=true;
    for(M r=m;r;r&=r-1)if(graph[g][low(r)]&m){ok=false;break;}
    if(ok)ind[g].push_back(m);
  }
 }
}
long long bad=0,all=0,steps=0,sum=0;
long long counter[8]{};
void clauses(int ar){
 fill_n(binN,24,0);neg.clear();pos.clear();
 set<M> seen;
 auto add=[&](M m,M s,M j,int k){
   if(pc(m)>ar)return;
   if(pc(m)==2){M a=m&-m,b=m^a;binN[low(a)]|=b;binN[low(b)]|=a;}
   if(seen.insert(m).second)neg.push_back({m,s,j,k});
 };
 for(int i=0;i<17;i++)for(M a=graph[gi][i];a;a&=a-1)add((1u<<i)|(a&-a),0,0,0);
 z[0]=0;
 for(M j=1;j<128;j++)z[j]=z[j&(j-1)]|row[low(j)];
 for(M s:ind[gi]){
  M j=0;
  for(int i=0;i<7;i++)if(!(s&row[i]))j|=1u<<i;
  int p=7-pc(s);
  assert(pc(j)<=p);
  if(pc(j)==p)pos.push_back({s|(j<<17),s,j,3});
  M avail=127^j;
  // y: all chosen rows can include rows already missing S, also others that trim away.
  // mixed: only those previously meeting S must contain a.
  for(M a=avail;a;a=(a-1)&avail){
   int gap=p-pc(a);
   if(0<=gap&&gap<=pc(j) && p+pc(s&z[a])<=ar){
    for(M b=j;;b=(b-1)&j){
      if(pc(b)==gap)add((s&z[a])|((a|b)<<17),s,a|b,1);
      if(!b)break;
    }
   }
   if(pc(a)+pc(j)==p+1)add((s&z[a])|(a<<17),s,a|j,2);
  }
  if(pc(j)==p)add(j<<17,s,j,1);
 }
}
// Encode a binary case split by its bit position and the length of its
// positive branch, in words. Leaves record only the witness, never a verdict.
vector<M> code;
int deep=0;
M leaf(Cl c){
 if(c.k==0)return 24u+(low(c.m)<<5)+(low(c.m&(c.m-1))<<10);
 if(c.k==4)return 28u+((U^c.m)<<5);
 auto k=lower_bound(ind[gi].begin(),ind[gi].end(),c.s)-ind[gi].begin();
 assert(k<1024 && ind[gi][k]==c.s);
 return 24u+c.k+(k<<5)+(c.j<<15);
}
bool dfs(M yes,M no,int depth){
 ++steps;
 M blocked=no;
 Cl reason[24]{};
 for(auto&c:neg)if(!(c.m&blocked)){
    M u=c.m&~yes;
    if(!u){code.push_back(leaf(c));return true;}
    if(!(u&(u-1))){blocked|=u;reason[low(u)]=c;}
 }
 Cl best{};int cost=100000;
 for(auto c:pos)if(!(c.m&yes)){
   M r=c.m&~blocked;
   int t=pc(r)*150+pc(c.m&~no);
   if(t>cost+140)continue;
   for(M i=r;i;i&=i-1)t-=pc(binN[low(i)]&~blocked);
   if(t<cost){best=c;cost=t;}
 }
 if(!best.m)return false;
 M b=best.m&~no;
 while(b){
   M t=b&-b;b-=t;
   int idx=code.size();
   code.push_back(0);
   if(blocked&t)code.push_back(leaf(reason[low(t)]));
   else if(!dfs(yes|t,no,depth+1))return false;
   code[idx]=low(t)+((code.size()-idx)<<5);
   no|=t;
 }
 code.push_back(leaf(best));
 return true;
}
int main(){
 load();
 ifstream in("profiles.txt");string line;
 ofstream dict("books.txt");
 for(int g=0;g<7;g++){
    for(M s:ind[g])dict<<(s|(pc(s)<<17))<<" ";
    dict<<"\n";
 }
 int len=0,mx=0;
 while(getline(in,line)){
  istringstream f(line);f>>gi;for(M&t:row)f>>t;
  int a,b;char comma;vector<M> live;
  while(f>>a>>comma>>b)live.push_back(a);
  clauses(4);
  bool found=false;int chosen=0;
  for(auto& group:groups[gi]){
   bool fit=true;
   for(auto u:live){bool cover=false;for(auto m:group)if(!(u&~m))cover=true;if(!cover)fit=false;}
   if(fit){
    auto r=pos.size();
    for(auto m:group)pos.push_back({U^m,0,0,4});
    code.clear();
    if(dfs(0,0,0)){found=true;break;}
    pos.resize(r);
   }
   chosen++;
  }
  if(!found)return 1;
  cout<<gi<<" "<<chosen;
  for(auto x:row)cout<<" "<<x;
  for(auto x:code)cout<<" "<<x;
  cout<<"\n";
  len+=code.size();mx=max<int>(mx,code.size());++all;
 }
 cerr<<"profiles "<<all<<" words "<<len<<" max "<<mx<<" nodes "<<steps<<"\n";
}
