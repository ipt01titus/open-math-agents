#define LATE_OMITTED
#ifdef B_PHASE
#include "arriveB.hpp"
#else
#include "arrivef.hpp"
#endif
using namespace Arrive;
#ifdef B_PHASE
constexpr int alternate=1;
#else
constexpr int alternate=2;
#endif
bool target(const Home&b,White z,int t){
 if(!(core&bit(t))||b.at(t)==K||!(ext(t,b.o)&~core))return true;
 if((b.o&bit(t))&&z.quota<=0)return true;
 int spend=!!(b.o&bit(t));
 return z.inbound(b,t,[&](White x,int s,bool promo){
    if(promo||s!=t||x.n!=1)abort();
    x.quota-=spend;
    return x.answer(b.remove(s),4,true);
 });
}
// Each phase has a separate checked table. A full-material success
// covers every initial captured piece. A full-material failure can be
// retried with the reduced stock appropriate to that piece.
int main(int argc,char**argv){
 if(argc!=4&&argc!=7)return 2;
 init();int t=atoi(argv[1]),i=atoi(argv[2]),n=atoi(argv[3]);
 if(t<0||t>=32||i<0||i>=32||n<0||n>4)return 2;
 int pl=0,ph=2,lo=0,hi=32;
 if(argc==7){pl=atoi(argv[4]);ph=pl+1;lo=atoi(argv[5]);hi=atoi(argv[6]);}
 if(pl<0||ph>2||lo<0||hi>32||lo>=hi)return 2;
 for(int p=pl;p<ph;++p){
   Home b=setup(p);
   if(b.at(t)==K||!(b.from(t)&bit(i)))return 2;
   vector<int> kinds;
   inbound(b,{},t,[&](Foe w){if(w.k==K)abort();kinds.push_back(w.k);return true;});
   if(kinds.empty())return 2;
   b=b.go(i,t);
   int f=p?alternate:0,g=p?0:alternate;
   if(b.at(f)!=R||!(b.quiet(f)&bit(g))||!(b.go(f,g).quiet(g)&bit(f))||!b.safe())return 2;
   U gaps=0;
   for(int u=lo;u<hi;++u){
     if(b.at(u)==K||!(ext(u,b.o)&~core))continue;
     cerr<<"target "<<p<<" "<<u<<" @"<<clock()*1e-6<<endl;
     White z;z.quota=n;
     bool simple=Extend::block(b,5,n,u)||target(b,z,u);
     U pass=0,all=0;
     for(int k:kinds){
       all|=bit(k);
       if(simple){pass|=bit(k);continue;}
       White x=z;x.s-=unit(Foe(t,k));
       cerr<<"piece "<<k<<" @"<<clock()*1e-6<<endl;
       if(target(b,x,u))pass|=bit(k);
     }
     if(core!=half)abort();
     gaps|=all&~pass;
     cout<<t<<" "<<i<<" "<<n<<" "<<p<<" "<<u<<" "<<all<<" "<<pass<<" "<<(pass==all?"PASS":"OPEN")<<endl;
   }
   cout<<"phase "<<t<<" "<<i<<" "<<n<<" "<<p<<" "<<lo<<" "<<hi<<" gaps "<<gaps<<endl;
 }
 return 0;
}
