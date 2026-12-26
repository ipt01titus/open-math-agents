#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=9)return 2;
 init();int t=atoi(argv[1]),k=atoi(argv[2]),kind=atoi(argv[3]),colorB=atoi(argv[4]),
 lo=atoi(argv[5]),hi=atoi(argv[6]),dep=atoi(argv[7]);Watch::effort=atoll(argv[8]);
 if(t<0||t>=32||k<N||k>Q||kind<N||kind>Q||lo<32||hi>64||lo>=hi||dep<1||dep>3)return 2;
 Home b=setup(0).go(13,20).remove(20);
 White z;z=z.add({20,R},true).drop(0).add({20,N},true);
 z.quota=2;
 bool found=false;White w;
 z.inbound(b,t,[&](White x,int s,bool promo){
   if(s==t&&!promo&&x.a[x.n-1].k==k){found=true;w=x;return false;}return true;
 });
 if(!found)return 2;
 w.quota-=!!(bit(t)&b.o);b=b.remove(t);
 if(w.n!=2||w.quota<0)return 2;
 int gap=0,n=0;U mask=0;
 for(int q=lo;q<hi;q++){
   if(kind==B&&colorB>=0&&color(q)!=colorB)continue;
   Watch::Outside v=Watch::Outside{}.add(Foe(q,kind));
   if(!Watch::valid(w,v))return 2;
   cerr<<"start "<<t<<" "<<k<<" "<<kind<<" "<<q<<" "<<dep<<" @"<<clock()*1e-6<<endl;
   bool ok=Watch::reply(b,w,v,3,dep,false);
   if(core!=half)abort();gap+=!ok;++n;
   int f=ok?fst(b.o&~Watch::rootWitness.o):-1;
   int dst=ok?(Watch::rootWitness.o&~b.o?fst(Watch::rootWitness.o&~b.o):q):-1;
   cout<<"switch "<<t<<" "<<k<<" "<<kind<<" "<<q<<" "<<dep<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<dst<<endl;
   if(ok)mask|=bit(q);
   cerr<<"stats "<<Watch::tests<<" "<<Watch::genHits<<" "<<Watch::cuts<<" "<<Watch::mem.size()<<" @"<<clock()*1e-6<<endl;
 }
 cout<<"switch_mask "<<t<<" "<<k<<" "<<kind<<" "<<colorB<<" "<<lo<<" "<<hi<<" "<<dep<<" "<<n<<" "<<gap<<" "<<hex<<mask<<dec<<endl;
 return gap!=0;
}
