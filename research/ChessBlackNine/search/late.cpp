#include "ext.hpp"
// No restriction on the squares of the two captures.
using namespace Extend;
int main(){
 init();
 Home b(start);
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}}){
   if(!b.safe()||b.at(m.a)!=m.t||!(b.quiet(m.a)&bit(m.b)))return 1;
   b=b.go(m.a,m.b);
 }
 if(!b.safe()||b.at(0)!=R||!(b.quiet(0)&bit(2)))return 1;
 Home c=b.go(0,2);
 if(!c.safe()||!(c.quiet(2)&1)||!(c.go(2,0)==b))return 1;
 for(const Home&v:{b,c}){
   int pairs=0,all=0,detailed=0;
   for(int t=0;t<32;t++){
     if(v.at(t)==K||!(ext(t,v.o)&~core))continue;
     bool simple=block(v,6,2,t);
     if(simple)++all;
     else ++detailed;
     if(!inbound(v,{},t,[&](Foe w){
       ++pairs;
       if(simple)return true;
       // These four destinations are empty. Return to a8 after
       // the landing, preserving the exact type and square.
       if(v.at(t)>=0||v.at(2)!=R||!(v.quiet(2,w.where())&1))return false;
       if(!afterMove(v.go(2,0),w,5,2))return false;
       cout<<"Rc8, "<<"PNBRQK"[w.k]<<char('a'+t%8)<<char('8'-t/8)<<" Ra8, PASS"<<endl;
       return true;
     })||core!=0xffffffff)return 1;
   }
   if(pairs!=84||all+detailed!=20)return 1;
   cout<<(v.at(0)==R?"Ra8":"Rc8")<<", targets "<<all<<" + "<<detailed<<", pairs "<<pairs<<", PASS"<<endl;
 }
}
