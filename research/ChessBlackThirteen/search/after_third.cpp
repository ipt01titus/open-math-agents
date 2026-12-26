#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=8)return 2;
 init();int p=atoi(argv[1]),k=atoi(argv[2]),color=atoi(argv[3]),lo=atoi(argv[4]),hi=atoi(argv[5]),depth=atoi(argv[6]);
 Watch::effort=atoll(argv[7]);
 if(p<0||p>2||k<N||k>B+1||k==P||lo<32||hi>64||depth<1||depth>3)return 2;
 // Rxe6 ...fxe6, Nxe6 ...Qxe6, Qxe6.
 Home b=setup(p==2?0:p);if(p==2)b=b.go(0,1);b=b.go(13,20).remove(20);
 if(b.at(11)!=Q||!(b.from(20)&bit(11)))abort();
 b=b.go(11,20).remove(20);
 White z;z=z.add({20,R},true).drop(0);z=z.add({20,N},true).drop(0);z=z.add({20,Q},true);z.quota=1;
 if(z.n!=1||z.s!=supply-4-1-64)abort();
 int gap=0,n=0;
 U mask=0;
 for(int q=lo;q<hi;q++){
   if(k==B&&color>=0&&color!=Reserves::color(q))continue;
   auto v=Watch::Outside{}.add(Foe(q,k));
   if(!Watch::valid(z,v))return 2;
   cerr<<"start "<<p<<" "<<k<<" "<<q<<" "<<depth<<" @"<<clock()*1e-6<<endl;
   bool ok=Watch::reply(b,z,v,3,depth,false);
   if(core!=half)abort();gap+=!ok;++n;
   int f=ok?fst(b.o&~Watch::rootWitness.o):-1;
   int t=ok?(Watch::rootWitness.o&~b.o?fst(Watch::rootWitness.o&~b.o):q):-1;
   cout<<"third "<<p<<" "<<k<<" "<<q<<" "<<depth<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<t<<endl;
   if(ok)mask|=bit(q);
   cerr<<"stats "<<Watch::tests<<" "<<Watch::genHits<<" "<<Watch::cuts<<" "<<Watch::mem.size()<<" @"<<clock()*1e-6<<endl;
 }
 cout<<"third_mask "<<p<<" "<<k<<" "<<color<<" "<<lo<<" "<<hi<<" "<<depth<<" "<<n<<" "<<gap<<" "<<hex<<mask<<dec<<endl;
 return gap!=0;
}
