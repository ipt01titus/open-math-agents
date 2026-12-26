#ifdef WIDE
#include "arrive3w.hpp"
#else
#include "arrive4.hpp"
#endif
using namespace Arrive;
// The first landing is either captured immediately, or omitted.
// Check changed-core moves in the resulting state for every second
// target. A separate verified transition on an unchanged placement
// is needed to combine these target checks.
int main(int argc,char**argv){
 if(argc!=9)return 2;
 init();int t=atoi(argv[1]),i=atoi(argv[2]),n=atoi(argv[3]),p=atoi(argv[4]),k=atoi(argv[5]),lo=atoi(argv[6]),hi=atoi(argv[7]),stage=atoi(argv[8]);
 if(t<0||t>=32||i>=32||n<0||n>4||p<0||p>1||k< -1||k>Q||lo<0||lo>=hi||hi>32||stage<4||stage>6)return 2;
 Home b=setup(p);
 if(stage==4){
   if(p)return 2;
   b=b.go(11,3);
 }else if(stage==6){
   if(p)return 2;
   if(!(b.quiet(14)&bit(22)))return 2;
   b=b.go(14,22);
 }
 if(b.at(t)==K)return 2;
 if(i>=0){
   if(!(b.from(t)&bit(i)))return 2;
   b=b.go(i,t);
 }else{
   if(b.o&bit(t)||t<8||k!=-1)return 2;
   core=half^bit(t);
   if(i==-2){
     if(!(b.quiet(14)&bit(22)))return 2;
     b=b.go(14,22);
   }
 }
 White z;z.quota=n;if(k>=0)z.s-=unit(Foe(t,k));
 if(!z.safe(b))return 2;
 int fail=0;
 for(int u=lo;u<hi;u++){
   if(!(core&bit(u))||b.at(u)==K||!(ext(u,b.o)&~core))continue;
   cerr<<"target "<<u<<" @"<<clock()*1e-6<<endl;
   int count=0,gap=0;
   bool generic=Extend::block(b,5,n,u);
   z.inbound(b,u,[&](White x,int s,bool promo){
     if(promo||s!=u||x.n!=1)abort();if(x.a[0].k!=N)return true;++count;
     if(!generic){
       x.quota-=!!(b.o&bit(s));
       if(x.quota>=0){bool ok=x.answer(b.remove(s),4,true);cout<<"detail "<<k<<" "<<u<<" "<<x.a[0].k<<" "<<(ok?"PASS":"OPEN")<<endl;if(!ok)++gap;}
     }
     return true;
   });
   cout<<t<<" "<<i<<" "<<n<<" "<<p<<" "<<k<<" "<<stage<<" "<<u<<" "<<count<<" "<<gap<<" "<<(gap?"OPEN":"PASS")<<endl;
   fail+=gap;
 }
 return fail!=0;
}
