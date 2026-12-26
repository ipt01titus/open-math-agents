#pragma once
#include "fastwide.hpp"
namespace Arrive{
using namespace Reserves;
Home setup(int phase){
 Home b(start);
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}}){
  if(!b.safe()||b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))abort();
  b=b.go(m.a,m.b);
 }
 if(!b.safe()||b.at(0)!=R||!(b.quiet(0)&bit(1)))abort();
 Home c=b.go(0,1);
 if(!c.safe()||!(c.quiet(1)&1)||!(c.go(1,0)==b))abort();
 if(phase)return c;return b;
}

string square(int i){string s="a8";s[0]+=i%8;s[1]-=i/8;return s;}
int types(Home b,int t){
 int mask=0;
 inbound(b,{},t,[&](Foe w){mask|=1<<w.k;return true;});
 return mask;
}
// Same first defense from both rook placements. No promotions possible
// before this first arrival. Give White the full initial reserve again,
// independently of the identity of the captured invader.
bool take(int t,int i,int count){
 Home b=setup(0), c=setup(1);
 if(b.at(t)==K||c.at(t)!=b.at(t)||!(b.from(t)&bit(i))||!(c.from(t)&bit(i)))return false;
 bool hit=b.at(t)>=0;
 int mask=types(b,t);
 if(mask!=types(c,t)||__builtin_popcount(mask)!=count||(mask&(1<<K)))return false;
 b=b.go(i,t);c=c.go(i,t);
 if(!(b.quiet(0)&bit(1))||!(c.quiet(1)&1)||!(b.go(0,1)==c)||!(c.go(1,0)==b))return false;
 White z;z.quota=4-hit;
 for(auto& q:{b,c}){
   if(!z.phase(q,5)||core!=half)return false;
   cout<<"First "<<(hit?"capture":"quiet")<<" on "<<square(t)<<", take from "<<square(i)<<", R"<<(q.at(0)==R?"a8":"c8")<<", pairs "<<count<<", remaining 5/"<<z.quota<<", PASS"<<endl;
 }
 return true;
}
} // namespace Arrive
