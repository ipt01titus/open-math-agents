#define LATE_OMITTED
#include "arrive.hpp"
// First arrival on move five, Black replies ...Qd7. For 6.Xe6
// keep any h5 occupant and all interior blockers. If White leaves
// all 31 squares other than h5 unchanged, answer ...g6 and use
// omitted.cpp 31. Otherwise inspect every change as in White::phase,
// except that 6.Xe6 has already been checked with all 32 squares.
using namespace Arrive;
int main(){
 init();
 Home b=setup(0);
 if(types(b,31)!=31 || b.at(31)>=0 || !(b.quiet(14)&bit(22)))return 1;
 White z;
 for(int k=0;k<K;k++){
    auto w=z.add({31,k},true);
    if(!w.safe(b)||!w.safe(b.go(14,22)))return 1;
    // h5 cannot reach e6. Keep both invaders. Exceptions proved
    // separately for a bishop or queen on h5 in h5concrete.cpp.
    if(!w.inbound(b,20,[&](White x,int t,bool prom){
       if(prom||t!=20)return false;
       if((k==B||k==Q)&&(x.a[1].k==N||x.a[1].k==R))return true;
       x.quota=2;
       return x.answer(b.remove(t),4);
    }))return 1;
    cout<<"5."<<"PNBRQ"[k]<<"h5 Qd7 6.Xe6 except B,Q paired with N,R, PASS"<<endl;
 }
 core&=~bit(31);
 if(!z.safe(b)||!z.safe(b.go(14,22)))return 1;
 U targets=core&~b.pc[K]&~bit(20);
 while(targets){
   int t=pop(targets);
   if(!(ext(t,b.o)&~core))continue;
   if(Extend::block(b,5,3,t))continue;
   if(!z.inbound(b,t,[&](White x,int t,bool prom){
      if(prom)return false;
      x.quota=3-!!(b.o&bit(t));
      return x.answer(b.remove(t),4);
   })){cerr<<"gap "<<t<<endl;return 1;}
 }
 cout<<"5.h5 Qd7 changes except e6, PASS"<<endl;
}
