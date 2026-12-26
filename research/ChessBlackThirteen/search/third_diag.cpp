#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();int p=atoi(argv[1]);Watch::effort=atoll(argv[2]);if(p<0||p>1)return 2;
 Home b=setup(p).go(13,20).remove(20).go(11,20).remove(20);
 White z;z=z.add({20,R},true).drop(0);z=z.add({20,N},true).drop(0);z=z.add({20,Q},true);z.quota=1;
 auto check=[&](const Home&c,const White&w){
   int f=fst(b.o&~c.o),t=fst(c.o&~b.o);
   bool s=w.safe(c);
   cout<<"try "<<p<<" "<<f<<" "<<t<<" safe "<<s<<endl;
   if(!s)return false;
   int gap=0,ct=0;
   auto land=[&](White r,int u,bool promo,const char*kind){
     if(promo)abort();
     r.quota-=!!(c.o&bit(u));if(r.quota<0)return true;
     ++ct;bool ok=Watch::generic(c.remove(u),r,2);gap+=!ok;
     if(!ok)cout<<"gap "<<p<<" "<<f<<" "<<t<<" "<<kind<<" "<<u<<" "<<r.a[r.n-1].k<<endl;
     return true;
   };
   for(int i=0;i<w.n;i++)w.internal(c,i,[&](White r,int u,bool promo){return land(r,u,promo,"inside");});
   for(int i=0;i<w.n;i++)if(!Watch::generic(c,w.drop(i,true),3)){
     ++gap;cout<<"gap "<<p<<" "<<f<<" "<<t<<" depart "<<w.a[i].t<<" "<<w.a[i].k<<endl;
   }
   U targets=core&~c.pc[K]&~w.o;
   while(targets){
     int u=pop(targets);if(!(ext(u,c.o|w.o)&~core))continue;
     w.inbound(c,u,[&](White r,int s,bool promo){return land(r,s,promo,"enter");});
   }
   bool wait=Watch::generic(c,w,3);
   cout<<"done "<<p<<" "<<f<<" "<<t<<" "<<ct<<" "<<gap<<" wait "<<wait<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
   return false;
 };
 z.captures(b,check);
 waits(b,z.o,[&](const Home&c){return check(c,z);});
 U m=b.pc[P]&0xff00;
 if(!(z.o&0xff000000ULL))while(m){int i=pop(m);if(!((b.o|z.o)&(bit(i+8)|bit(i+16))))check(b.go(i,i+16),z);}
}
