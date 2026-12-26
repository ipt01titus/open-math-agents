#define LATE_OMITTED
#include "watch.hpp"
using namespace Arrive;
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();int mode=atoi(argv[1]);Watch::effort=atoll(argv[2]);
 Home b;
 White w;
 int d=4;
 if(mode==0){
   // p1 e6 second Nxe6, instead of taking the knight, switch to a8.
   b=setup(1).go(13,20).remove(20);
   w=w.add({20,R},true).drop(0).add({20,N},true);
   w.quota=2;
   if(!(b.quiet(2,w.o)&bit(0)))abort();
   b=b.go(2,0);
 }else if(mode==1){
   // p0 Nxc6 bxc6 Rb8+ Rxb8
   b=setup(0).go(9,18);
   w=w.add({18,N},true).drop(0).add({1,R},true).drop(0);w.quota=3;
   if(!(b.from(1)&bit(0)))abort();
   b=b.go(0,1);
 }else if(mode==2){
   // First Nxc6 ...bxc6; test a new b8/c8 waiting pair,
   // treating the a8->b8 transition separately.
   b=setup(0).go(9,18).go(0,1);
   w=w.add({18,N},true).drop(0);w.quota=3;d=5;
 }else if(mode==3||mode==4){
   // Alternative first Nxc6 ...Qxc6, phase 0 or 1.
   b=setup(mode-3).go(11,18);
   w=w.add({18,N},true).drop(0);w.quota=3;d=5;
 }else if(mode==5||mode==6){
   // First Bxa7 (or Rxa7), from phase c8. Bring the rook to a8
   // without sacrificing the knight on c6.
   b=setup(1).remove(8);
   w=w.add({8,mode==5?B:R},true);w.quota=3;d=5;
   if(!(b.quiet(2,w.o)&bit(0)))abort();
   b=b.go(2,0);
 }else if(mode==7){
   // After first Rxe6 ...fxe6, prefer a8-b8 rather than a8-c8.
   b=setup(0).go(13,20).go(0,1);
   w=w.add({20,R},true).drop(0);w.quota=3;d=5;
 }else if(mode==8||mode==9){
   // First Rxb7/Qxb7, ...Rb8. Both initial rook phases give
   // this identical position. Diagnose the next landing, not
   // the already-rejected uniform five-landing solver.
   b=setup(0).remove(9).go(0,1);
   w=w.add({9,mode==8?R:Q},true);w.quota=3;d=5;
 }else return 2;
 if(!w.safe(b))return 2;
 int ct=0,gap=0;
 auto land=[&](White r,int u,bool promo,const char*kind){
   if(promo)abort();r.quota-=!!(b.o&bit(u));if(r.quota<0)return true;
   ++ct;bool ok=Watch::generic(b.remove(u),r,d-1);gap+=!ok;
   if(!ok)cout<<"gap "<<mode<<" "<<kind<<" "<<u<<" "<<r.a[r.n-1].k<<endl;
   return true;
 };
 for(int i=0;i<w.n;i++)w.internal(b,i,[&](White r,int u,bool promo){return land(r,u,promo,"inside");});
 for(int i=0;i<w.n;i++)if(!Watch::generic(b,w.drop(i,true),d)){
   ++gap;cout<<"gap "<<mode<<" depart "<<w.a[i].t<<" "<<w.a[i].k<<endl;
 }
 U targets=core&~b.pc[K]&~w.o;
 while(targets){
   int u=pop(targets);if(!(ext(u,b.o|w.o)&~core))continue;
   if(w.n==0&&Watch::limited([&](){return Extend::block(b,d,w.quota,u);}))continue;
   w.inbound(b,u,[&](White r,int s,bool promo){return land(r,s,promo,"enter");});
 }
 bool wait=Watch::generic(b,w,d);
 cout<<"done "<<mode<<" "<<ct<<" "<<gap<<" wait "<<wait<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
}
