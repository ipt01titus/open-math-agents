#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=8)return 2;
 init();int mode=atoi(argv[1]),kind=atoi(argv[2]),colorB=atoi(argv[3]),lo=atoi(argv[4]),hi=atoi(argv[5]),dep=atoi(argv[6]);Watch::effort=atoll(argv[7]);
 if(mode<0||mode>2||kind<N||kind>Q||lo<32||hi>64||lo>=hi||dep<1||dep>3)return 2;
 Home b=setup(0).go(13,20).remove(20).go(11,20).remove(20).go(0,3);
 White z;z=z.add({20,R},true).drop(0).add({20,N},true).drop(0).add({20,Q},true);z.quota=1;
 U sources=Foe(20,Q).reach(b.o|z.o)&~core;
 int d=2;
 if(mode==0){
   if(b.o&bit(13))abort();z=z.drop(0).add({13,Q},false);
 }else if(mode==1){
   if(kind!=Q)return 2;
   z=z.drop(0,true);d=3;
 }else{
   if(b.at(21)!=N)abort();b=b.remove(21);
   z=z.add({21,N},true);z.quota=0;
 }
 int gap=0,n=0;U mask=0;
 for(int q=lo;q<hi;q++){
   if(mode==1&&!(sources&bit(q)))continue;
   if(kind==B&&colorB>=0&&color(q)!=colorB)continue;
   Watch::Outside v=Watch::Outside{}.add(Foe(q,kind));
   if(!Watch::valid(z,v))return 2;
   cerr<<"start "<<mode<<" "<<kind<<" "<<q<<" "<<dep<<" @"<<clock()*1e-6<<endl;
   bool ok=Watch::reply(b,z,v,d,dep,false);
   if(core!=half)abort();gap+=!ok;++n;
   int f=ok?fst(b.o&~Watch::rootWitness.o):-1;
   int dst=ok?(Watch::rootWitness.o&~b.o?fst(Watch::rootWitness.o&~b.o):q):-1;
   cout<<"rd8 "<<mode<<" "<<kind<<" "<<q<<" "<<dep<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<dst<<endl;
   if(ok)mask|=bit(q);
   cerr<<"stats "<<Watch::tests<<" "<<Watch::genHits<<" "<<Watch::cuts<<" "<<Watch::mem.size()<<" @"<<clock()*1e-6<<endl;
 }
 cout<<"rd8_mask "<<mode<<" "<<kind<<" "<<colorB<<" "<<lo<<" "<<hi<<" "<<dep<<" "<<n<<" "<<gap<<" "<<hex<<mask<<dec<<endl;
 return gap!=0;
}
