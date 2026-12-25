#include "strip.hpp"
using namespace Strip;
// Supplement to early.cpp. Keep the sixth landing free after every
// first landing on turn five, and selected quiet ones on turn four.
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
   int quiet=0,charged=0;
   while(u){
     int t=pop(u);
     bool cap=bit(t)&b.o;
     if(cap && !(stage==4 && t==20))continue;
     if(stage==3 && (t==17||t==22||t==26||t==28||t==31))continue;
     if(!inbound(b,{},t,[&](Foe){
        ++(cap?charged:quiet);
        return (ext(t,b.o)&~core)!=0;
     }))return 1;
     if(!Strip::block(b,6,1,t)||core!=0xffffffff){
      cerr<<"Unproved "<<stage<<" "<<t<<endl;return 1;
     }
   }
   if(stage==4 && (quiet!=58||charged!=4))return 1;
   cout<<"Turn "<<stage+1<<", quiet pairs "<<quiet<<", charged e6 pairs "<<charged<<", free sixth landing, PASS"<<endl;
 }
}
