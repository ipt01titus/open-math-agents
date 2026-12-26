#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=14)return 2;
 init();int t=atoi(argv[1]),i=atoi(argv[2]),p=atoi(argv[3]),k=atoi(argv[4]),u=atoi(argv[5]),x=atoi(argv[6]),
  kind=atoi(argv[7]),col=atoi(argv[8]),lo=atoi(argv[9]),hi=atoi(argv[10]),dep=atoi(argv[11]),quota=atoi(argv[12]);
 Watch::effort=atoll(argv[13]);
 if(p<0||p>1||t<0||t>=32||u<0||u>=32||k<N||k>Q||x<N||x>Q||kind<N||kind>Q||
    lo<32||hi>64||lo>=hi||dep<1||quota<0||quota>4)return 2;
 Home b=setup(p);
 if(!(b.from(t)&bit(i))||!(types(b,t)&bit(k))||(b.o&bit(t))==0)return 2;
 b=b.go(i,t);White z;z.quota=quota;z.s-=unit(Foe(t,k));
 bool possible=false;White observed;
 z.inbound(b,u,[&](White w,int s,bool promo){
   if(s==u&&!promo&&w.a[0].k==x){observed=w;possible=true;return false;}return true;
 });
 if(!possible)return 2;z=observed;
 // NB z has just one entering figure. Budget after the actual second landing.
 z.quota-=!!(b.o&bit(u));b=b.remove(u);
 if(z.quota<0||z.n!=1)return 2;
 U mask=0;int n=0,gap=0;
 for(int q=lo;q<hi;q++){
   if(kind==B&&col>=0&&color(q)!=col)continue;
   Watch::Outside v=Watch::Outside{}.add(Foe(q,kind));
   if(!Watch::valid(z,v))return 2;
   cerr<<"start "<<p<<" "<<q<<" "<<dep<<" @"<<clock()*1e-6<<endl;
   bool ok=Watch::reply(b,z,v,4,dep,false);
   if(core!=half)abort();gap+=!ok;++n;
   int f=ok?fst(b.o&~Watch::rootWitness.o):-1;
   int dest=ok?(Watch::rootWitness.o&~b.o?fst(Watch::rootWitness.o&~b.o):q):-1;
   cout<<"second "<<t<<" "<<i<<" "<<p<<" "<<k<<" "<<u<<" "<<x<<" "<<kind<<" "<<q<<" "<<dep<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<dest<<endl;
   if(ok)mask|=bit(q);
   cerr<<"stats "<<Watch::tests<<" "<<Watch::genHits<<" "<<Watch::cuts<<" "<<Watch::mem.size()<<" @"<<clock()*1e-6<<endl;
 }
 cout<<"second_mask "<<t<<" "<<i<<" "<<p<<" "<<k<<" "<<u<<" "<<x<<" "<<kind<<" "<<lo<<" "<<hi<<" "<<dep<<" "<<n<<" "<<gap<<" "<<hex<<mask<<dec<<endl;
 return gap!=0;
}
