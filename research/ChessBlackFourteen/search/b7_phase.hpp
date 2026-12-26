#pragma once
#include "b7_event.hpp"
namespace B7Event {
bool take_or_move(State& s,int f,int t){
 if(f<0||t<0||f>=32||t>=32||s.b.at(f)<0)return false;
 int j=0;while(j<s.w.n&&s.w.a[j].t!=t)++j;
 if(j<s.w.n){
   if(s.w.a[j].k==K||!(s.b.from(t,s.w.o)&bit(f)))return false;
   s.w=s.w.drop(j);
 }else if(!(s.b.quiet(f,s.w.o)&bit(t)))return false;
 s.b=s.b.go(f,t);
 return s.w.safe(s.b);
}
// Event code and coordinate specify an overapproximated White move.
// Visit every internal landing, possible outside entry, departure,
// and unchanged core state. A promotion is flagged separately.
template<class F> void all_events(const State& s,F visit,bool wait=true){
 auto land=[&](White w,int t,bool prom,int op,int j){
   State v=s;v.w=w;v.w.quota-=!!(s.b.o&bit(t));
   if(v.w.quota<0)return true;
   v.b=s.b.remove(t);v.d--;
   visit(op,j,t,w.a[w.n-1].k,prom,v);return true;
 };
 for(int j=0;j<s.w.n;j++)s.w.internal(s.b,j,[&](White w,int t,bool p){return land(w,t,p,1,j);});
 for(int j=0;j<s.w.n;j++){
   if(s.w.a[j].k==P&&!(bit(s.w.a[j].t-8)&~core))continue;
   if(s.w.a[j].k!=P&&!(s.w.a[j].reach(s.b.o|s.w.o)&~core))continue;
   State v=s;v.w=s.w.drop(j,true);
   visit(3,j,s.w.a[j].t,s.w.a[j].k,false,v);
 }
 U targets=core&~s.b.pc[K]&~s.w.o;
 while(targets){
   int t=pop(targets);
   if(!(ext(t,s.b.o|s.w.o)&~core))continue;
   s.w.inbound(s.b,t,[&](White w,int u,bool p){return land(w,u,p,2,-1);});
 }
 if(wait)visit(0,-1,-1,-1,false,s);
}
}
