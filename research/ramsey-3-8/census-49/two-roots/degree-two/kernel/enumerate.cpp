// Generate untrusted enumeration hints. The pruning tests used by Lean
// are independent of the order and scoring heuristics below.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
using m=__uint128_t;
int pc(m a){return __builtin_popcountll(a)+__builtin_popcountll(a>>64);}
int low(m a){return (uint64_t)a?__builtin_ctzll(a):64+__builtin_ctzll(a>>64);}
unsigned g[17];
vector<int> masks;
m full;
struct req {unsigned s;int slack;m hit;};
vector<req> all;
int gi;
int selected[7];
ofstream ops("ops.txt"),leaves("profiles.txt");
void visit(int d,m cand){
 if(d==7){
    ops<<"4\n";leaves<<gi;
    for(int i=6;i>=0;i--)leaves<<" "<<masks[selected[i]];
    leaves<<"\n";return;
 }
 m old=cand;
 for(auto& c:all)if(!c.slack)cand&=c.hit;
 m branch=cand;int score=pc(cand),pivot=-1;
 for(int k=0;k<int(all.size());k++){
  auto&c=all[k];if(c.slack>=7-d)continue;
  m b=cand&c.hit;
  int p=pc(b);
  if(p<score){branch=b;score=p;pivot=k;if(!p)break;}
 }
 m cut=old&~cand;
 while(cut){
  int best=0,idx=-1;m chosen=0;
  for(int k=0;k<int(all.size());k++){
   auto& c=all[k];if(c.slack)continue;
   int v=pc(cut&~c.hit);
   if(v>best)best=v,chosen=c.hit,idx=k;
  }
  cut&=chosen;
  ops<<"1 "<<idx<<"\n";
 }
 if(pivot>=0)ops<<"2 "<<pivot<<"\n";
 while(branch){
   m b=branch&-branch;branch-=b;
   ops<<"3 "<<low(b)<<"\n";selected[d]=low(b);
   for(auto& c:all)if(!(c.hit&b))--c.slack;
   visit(d+1,cand);
   for(auto& c:all)if(!(c.hit&b))++c.slack;
   cand^=b;
 }
 ops<<"0\n";
}
int main(){
 ifstream in("seventeen.txt");
 for(gi=0;gi<7;++gi){
  for(int i=0;i<17;i++)in>>g[i];masks.clear();all.clear();
  for(unsigned s=0;s<131072;s++){
   unsigned ban=0;
   for(unsigned u=s;u;u&=u-1)ban|=g[__builtin_ctz(u)];
   if(ban&s)continue;
   if((ban|s)==131071)masks.push_back(s);
   all.push_back({s,7-__builtin_popcount(s),0});
  }
  full=(m(1)<<masks.size())-1;
  for(auto& c:all)for(int i=0;i<int(masks.size());i++)if(masks[i]&c.s)c.hit|=m(1)<<i;
  visit(0,full);
 }
}
