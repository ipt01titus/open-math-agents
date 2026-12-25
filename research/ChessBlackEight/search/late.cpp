// Quiet opening, then ...Ra8-c8-a8 until the first White landing.
// Test both phases separately, including every possible first capture.
#include "strip.hpp"
using namespace Strip;
int main(){
 init();
 core=0xffffffff;
 Home b(start);
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}}){
   if(!b.safe() || b.at(m.a)!=m.t || !(b.quiet(m.a)&bit(m.b)))return 1;
   b=b.go(m.a,m.b);
 }
 if(!b.safe() || b.at(0)!=R || !(b.quiet(0)&bit(2)))return 1;
 Home c=b.go(0,2);
 if(!c.safe() || !(c.quiet(2)&bit(0)) || !(c.go(2,0)==b))return 1;
 for(const Home&v:{b,c}){
   U u=core&~v.pc[K];
   int targets=0,quiet=0,capture=0;
   while(u){
     int t=pop(u);
     if(!inbound(v,{},t,[&](Foe){
        ++((v.o&bit(t))?capture:quiet);
        return (ext(t,v.o)&~core)!=0;
     }))return 1;
     if(!(ext(t,v.o)&~core))continue;
     bool first = v.o&bit(t);
     bool ok=Strip::block(v,6,1+first,t);
     if(!ok)return 1;
     ++targets;
   }
   if(targets!=20 || quiet!=58 || capture!=26)return 1;
   cout<<"Rook "<<(v.o&1?"a8":"c8")<<", targets "<<targets
       <<", noncapture pairs "<<quiet<<", capture pairs "<<capture
       <<", sixth landing with at most one capture among landings two to five, PASS"<<endl;
 }
}
