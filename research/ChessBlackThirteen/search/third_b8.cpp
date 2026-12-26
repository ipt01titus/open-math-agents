#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=6)return 2;
 init();int kind=atoi(argv[1]),lo=atoi(argv[2]),hi=atoi(argv[3]),depth=atoi(argv[4]);Watch::effort=atoll(argv[5]);
 if(kind<N||kind>Q||lo<32||hi>64||depth<1||depth>3)return 2;
 Home b=setup(0).go(9,18).go(0,1).remove(1);
 White z;z=z.add({18,N},true).drop(0).add({1,R},true).drop(0).add({1,R},true);
 z.quota=2;
 if(z.n!=1||z.s!=supply-1-8)return 2;
 int gap=0,n=0;U mask=0;
 for(int q=lo;q<hi;q++){
   Watch::Outside v=Watch::Outside{}.add(Foe(q,kind));
   if(!Watch::valid(z,v))return 2;
   cerr<<"start "<<kind<<" "<<q<<" "<<depth<<" @"<<clock()*1e-6<<endl;
   bool ok=Watch::reply(b,z,v,3,depth,false);
   if(core!=half)abort();gap+=!ok;++n;
   int f=ok?fst(b.o&~Watch::rootWitness.o):-1;
   int t=ok?(Watch::rootWitness.o&~b.o?fst(Watch::rootWitness.o&~b.o):q):-1;
   cout<<"b8third "<<kind<<" "<<q<<" "<<depth<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<t<<endl;
   if(ok)mask|=bit(q);
   cerr<<"stats "<<Watch::tests<<" "<<Watch::genHits<<" "<<Watch::cuts<<" "<<Watch::mem.size()<<" @"<<clock()*1e-6<<endl;
 }
 cout<<"b8third_mask "<<kind<<" "<<lo<<" "<<hi<<" "<<depth<<" "<<n<<" "<<gap<<" "<<hex<<mask<<dec<<endl;
 return gap!=0;
}
