#define LATE_OMITTED
#include "queen.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=5)return 2;
 init();int p=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),dep=atoi(argv[4]);
 if(p<0||p>1||lo<32||hi>64||lo>=hi||dep<1||dep>3)return 2;
 Home b=setup(p);
 if(b.at(20)!=B||!(b.from(20)&bit(13)))return 2;
 b=b.go(13,20);
 auto z=White{}.add({20,R},true).drop(0);z.quota=2;
 if(z.s!=supply-4||b.at(20)!=P)return 2;
 b=b.remove(20);z=z.add({20,N},true);
 if(z.s!=supply-5||!(z.s&64)||!core)return 2;
 int bad=0;
 for(int q=lo;q<hi;q++){
   cerr<<"queen "<<p<<" "<<q<<" start "<<clock()*1e-6<<endl;
   bool ok=Queen::reply(b,z,q,4,dep,false);
   if(core!=half)abort();bad+=!ok;
   cout<<"queen "<<p<<" "<<q<<" "<<dep<<" "<<(ok?"PASS":"OPEN")<<endl;
   cerr<<"stats "<<Queen::tests<<" "<<Queen::genTests<<" "<<Queen::genHits<<" "<<Queen::mem.size()<<" "<<clock()*1e-6<<endl;
 }
 return !!bad;
}
