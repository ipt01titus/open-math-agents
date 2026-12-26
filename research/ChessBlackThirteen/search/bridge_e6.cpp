#define LATE_OMITTED
#include "queen.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();int p=atoi(argv[1]);if(p<0||p>1)return 2;
 // After the second landing Nxe6, answer with ...Qxe6.
 Home b=setup(p).go(13,20).remove(20);
 if(b.at(11)!=Q||!(b.from(20)&bit(11)))abort();
 b=b.go(11,20);
 White z;z=z.add({20,R},true).drop(0);z=z.add({20,N},true).drop(0);z.quota=2;
 if(z.n!=0||z.s!=supply-4-1||!z.safe(b))return 2;
 // Arbitrarily many subsequent waits are handled by the old closed
 // invariant on a genuine next black move. This is NOT a free pass.
 bool wait=Queen::generic(b,z,4);
 cout<<"wait "<<p<<" "<<(wait?"PASS":"OPEN")<<endl;
 if(!wait)return 1;
 int checked=0,open=0;
 U targets=core&~b.pc[K];
 while(targets){
  int t=pop(targets);
  if(!(ext(t,b.o)&~core))continue;
  if(Extend::block(b,4,z.quota,t)){
    cout<<"target "<<p<<" "<<t<<" GENERIC PASS"<<endl;
    continue;
  }
  z.inbound(b,t,[&](White w,int at,bool promo){
    if(w.n!=1||at!=t||promo)abort();
    w.quota-=!!(bit(t)&b.o);
    bool ok=Queen::generic(b.remove(t),w,3);
    ++checked;open+=!ok;
    cout<<"event "<<p<<" "<<t<<" "<<w.a[0].k<<" "<<(ok?"PASS":"OPEN")<<endl;
    if(!ok&&(t!=20||w.a[0].k!=Q))open+=100;
    return true;
  });
 }
 cout<<"bridge "<<p<<" "<<checked<<" "<<open<<" "<<(open==1?"ONE GAP":open==0?"PASS":"OPEN")<<endl;
 return open>1;
}
