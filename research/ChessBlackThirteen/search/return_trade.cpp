#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
namespace Return {
int repDepth=1;
int squareOutside,defender;
string choice;
// The traded-for Black piece is still on squareOutside. It has not
// been counted as part of the home until an actual safe return move.
bool returnAnswer(const Home&b,const White&z,int d){
 choice="none";
 if(d==0&&z.lives(b)){choice="generic_final";return true;}
 if(d>0&&Watch::generic(b,z,d)){choice="generic";return true;} // ignore outside defender
 U opts=atk(defender,squareOutside,b.o|z.o|~core)&core&~b.o;
 // A black king cannot have gone outside, and a black pawn cannot
 // return toward its home. Only N/B/R/Q use this return route.
 for(int i=0;i<z.n;i++)if(z.a[i].k==K)opts&=~z.a[i].where();
 while(opts){
   int t=pop(opts);
   Home c=b;c.pc[defender]|=bit(t);c.o|=bit(t);
   White w=z;
   for(int i=0;i<w.n;i++)if(w.a[i].t==t){w=w.drop(i);break;}
   if(d==0&&w.safe(c)){choice="return_"+to_string(t);return true;}
   if(d>0&&Watch::limited([&](){return w.keep(c,d); })){choice="return_"+to_string(t);return true;}
 }
 return false;
}
bool lost(const Home&b,const White&z,int d,int kind){
 choice="none";
 if(Watch::generic(b,z,d)){choice="generic";return true;}
 if(!unit(Foe(squareOutside,kind)))return false;
 Watch::Outside w=Watch::Outside{}.add(Foe(squareOutside,kind));
 bool ok=Watch::reply(b,z,w,d,repDepth,false);
 if(ok)choice="observed";return ok;
}
// An exterior capture by Black, followed by every possible White
// move and a certified response. The exterior defender is not used
// as an attacker or blocker during the safety checks.
bool trade(const Home&b,const White&z,int d,int i,int q,int captured){
 squareOutside=q;defender=b.at(i);
 if(defender<N||defender>Q||captured<N||captured>Q)return false;
 if(!(b.from(q,z.o)&bit(i))||!Watch::count(z.s,unit(Foe(q,captured))))return false;
 Home c=b.remove(i);
 White w=z;w.s-=unit(Foe(q,captured));
 if(!w.safe(c)){cout<<"trade_fail safe"<<endl;return false;}
 int gaps=0,ct=0;
 auto land=[&](White r,int t,bool promo,const char*what){
   if(promo)abort(); // this probe has no core promotion sources
   if((c.o&bit(t))&&--r.quota<0)return true;
   ++ct;bool ok=returnAnswer(c.remove(t),r,d-1);
   cout<<"trade_event "<<what<<" "<<t<<" "<<r.a[r.n-1].k<<" "<<choice<<" "<<(ok?"PASS":"OPEN")<<endl;
   if(!ok)++gaps;
   return true;
 };
 // Unchanged upper placement, no capture of our exterior defender.
 bool okWait=returnAnswer(c,w,d);
 cout<<"trade_wait "<<choice<<" "<<(okWait?"PASS":"OPEN")<<endl;
 if(!okWait)++gaps;
 // If the defender is captured by a white OUTSIDE piece, its actual
 // capturer is known to occupy q, for every possible original type.
 // Allow all P/K possibilities and all material-compatible pieces;
 // do not assume any blocker or necessary checking condition.
 for(int kind=P;kind<=K;kind++){
   Foe f(q,kind);
   if(!Watch::count(w.s,unit(f)))continue;
   bool ok=lost(c,w,d,kind);
   cout<<"trade_lost "<<kind<<" "<<choice<<" "<<(ok?"PASS":"OPEN")<<endl;
   if(!ok)++gaps;
 }
 for(int j=0;j<w.n;j++){
   w.internal(c,j,[&](White r,int t,bool promo){return land(r,t,promo,"inside");});
   Foe f=w.a[j];White r=w.drop(j,true);
   if(!(f.k==P&&!(bit(f.t-8)&~core))){
     // Quiet departure (or capture elsewhere outside): it leaves
     // the black exterior defender available.
     bool ok=returnAnswer(c,r,d);
     cout<<"trade_depart "<<f.k<<" "<<choice<<" "<<(ok?"PASS":"OPEN")<<endl;
     if(!ok)++gaps;
     // Departure to q may capture the outside defender. A piece at
     // q is then an observed attacker. Overapproximate geometry.
     if(f.reach(c.o|w.o)&bit(q)){
       bool cap=lost(c,r,d,f.k);
       cout<<"trade_depart_capture "<<f.k<<" "<<choice<<" "<<(cap?"PASS":"OPEN")<<endl;
       if(!cap)++gaps;
     }
   }
 }
 U targets=core&~c.pc[K]&~w.o;
 while(targets){
   int t=pop(targets);
   if(!(ext(t,c.o|w.o)&~core))continue;
   w.inbound(c,t,[&](White r,int s,bool promo){return land(r,s,promo,"enter");});
 }
 cout<<"trade "<<i<<" "<<q<<" "<<captured<<" "<<d<<" "<<ct<<" "<<gaps<<" "<<(gaps?"OPEN":"PASS")<<endl;
 return !gaps;
}
}
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;
 init();int p=atoi(argv[1]),q=atoi(argv[2]);Return::repDepth=atoi(argv[3]);Watch::effort=atoll(argv[4]);
 if(p<0||p>1||q<32||q>=64)return 2;
 Home b=setup(p).go(13,20).remove(20).go(11,20).remove(20);
 White z;z=z.add({20,R},true).drop(0).add({20,N},true).drop(0).add({20,Q},true);z.quota=1;
 bool ok;
 if(argc==6){
   b=setup(p).go(13,20).remove(20);
   z=White{}.add({20,R},true).drop(0).add({20,N},true);z.quota=2;
   ok=Return::trade(b,z,4,21,q,Q);
 }else ok=Return::trade(b,z,3,21,q,N);
 if(core!=half)abort();return !ok;
}
