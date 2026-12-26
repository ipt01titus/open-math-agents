#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=9)return 2;
 init();int p=atoi(argv[1]),kn=atoi(argv[2]),bp=atoi(argv[3]),kind=atoi(argv[4]),
 lo=atoi(argv[5]),hi=atoi(argv[6]),dep=atoi(argv[7]);Watch::effort=atoll(argv[8]);
 if(p<0||p>1||kn<32||kn>=64||bp<32||bp>=64||kn==bp||kind<B||kind>R||dep<1||dep>3||lo<32||hi>64)return 2;
 Home b=setup(p).go(13,20).remove(20).go(11,20).remove(20);
 White z;z=z.add({20,R},true).drop(0).add({20,N},true).drop(0).add({20,Q},true);z.quota=1;
 auto v=Watch::Outside{}.add(Foe(kn,N)).add(Foe(bp,B));
 if(!Watch::valid(z,v))return 2;
 int gap=0,n=0;U mask=0;
 for(int q=lo;q<hi;q++){
   if(q==kn||q==bp||(kind==B&&color(q)==color(bp)))continue;
   auto w=v.add(Foe(q,kind));
   if(!Watch::valid(z,w))return 2;
   cerr<<"start "<<p<<" "<<kn<<" "<<bp<<" "<<kind<<" "<<q<<" "<<dep<<" @"<<clock()*1e-6<<endl;
   bool ok=Watch::reply(b,z,w,3,dep,false);
   if(core!=half)abort();gap+=!ok;++n;
   int f=ok?fst(b.o&~Watch::rootWitness.o):-1;
   int t=ok&&Watch::rootWitness.o&~b.o?fst(Watch::rootWitness.o&~b.o):-1;
   cout<<"triple "<<p<<" "<<kn<<" "<<bp<<" "<<kind<<" "<<q<<" "<<dep<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<t<<endl;
   if(ok)mask|=bit(q);
   cerr<<"stats "<<Watch::tests<<" "<<Watch::genHits<<" "<<Watch::cuts<<" "<<Watch::mem.size()<<" @"<<clock()*1e-6<<endl;
 }
 cout<<"triple_mask "<<p<<" "<<kn<<" "<<bp<<" "<<kind<<" "<<lo<<" "<<hi<<" "<<dep<<" "<<n<<" "<<gap<<" "<<hex<<mask<<dec<<endl;
 return gap!=0;
}
