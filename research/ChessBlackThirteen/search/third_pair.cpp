#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=6)return 2;
 init();int p=atoi(argv[1]),kn=atoi(argv[2]),bp=atoi(argv[3]),dep=atoi(argv[4]);Watch::effort=atoll(argv[5]);
 if(p<0||p>1||kn<32||kn>=64||bp<32||bp>=64||kn==bp||dep<1||dep>3)return 2;
 Home b=setup(p).go(13,20).remove(20).go(11,20).remove(20);
 White z;z=z.add({20,R},true).drop(0);z=z.add({20,N},true).drop(0);z=z.add({20,Q},true);z.quota=1;
 Watch::Outside v=Watch::Outside{}.add(Foe(kn,N)).add(Foe(bp,B));
 if(!Watch::valid(z,v))return 2;
 bool ok=Watch::reply(b,z,v,3,dep,false);
 if(core!=half)abort();
 int f=ok?fst(b.o&~Watch::rootWitness.o):-1;
 int t=ok&&Watch::rootWitness.o&~b.o?fst(Watch::rootWitness.o&~b.o):-1;
 cout<<"pair "<<p<<" "<<kn<<" "<<bp<<" "<<dep<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<t<<endl;
 cerr<<"stats "<<Watch::tests<<" "<<Watch::genHits<<" "<<Watch::cuts<<" "<<Watch::mem.size()<<" @"<<clock()*1e-6<<endl;
 return !ok;
}
