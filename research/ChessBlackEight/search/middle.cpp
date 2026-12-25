#include "band.hpp"
// After three and four Black moves. The first strike is free
// except on e6 or f7. At most one charged capture through landing six.
using namespace Band;
int main(){
 init();
 Home b(start);
 int stage=0;
 for(M m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}}){
   if(!b.safe() || b.at(m.a)!=m.t || !(b.quiet(m.a)&bit(m.b)))return 1;
   b=b.go(m.a,m.b);
   if(++stage<3)continue;
   if(!b.safe())return 1;
   U u=core&~b.pc[K];
   int quiet=0,charges=0,freeHits=0;
   while(u){
     int t=pop(u);bool paid=t==20||t==13;
     bool cap=bit(t)&b.o;
     if(!inbound(b,{},t,[&](Foe){
        ++(cap?(paid?charges:freeHits):quiet);
        return (ext(t,b.o)&~core)!=0;
     }))return 1;
     if(!block(b,6,1+(cap&&!paid),t)||core!=0xffffffff){
      cerr<<"Unproved "<<stage<<" "<<t<<endl;return 1;
     }
   }
   cout<<"Turn "<<stage+1<<", geometric pairs. Quiet "<<quiet<<", first capture free "<<freeHits<<", first capture charged "<<charges<<", PASS"<<endl;
 }
}
