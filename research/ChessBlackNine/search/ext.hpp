#pragma once
#include "keep.hpp"
namespace Extend {
// Every landing capture costs one, including the last. For a known
// White occupant, test departure, relocation and new inbound moves.
// d is in 1..5 and n is in 0..2. The memo ranges for check and stay
// are disjoint on this domain.
using Known::remember;
constexpr int tail=0;
int spend(const Home&b,int t){return !!(b.o&bit(t));}
bool hold(const Home&b,int d,int n);
bool block(const Home&b,int d,int n,int t);
bool stay(const Home&b,Foe w,int d,int n);
template<class F> bool forget(Foe w,F act){
 U save=core;core&=~w.where();bool result=act();core=save;return result;
}
bool afterMove(const Home&b,Foe w,int d,int n){
 if(!b.safe(w))return false;
 if(forget(w,[&](){return hold(b,d,n);}))return true;
 if(d==1)return Known::final(b,w);
 return stay(b,w,d,n);
}
bool respond(const Home& b,Foe w,Foe x,int d,int n){
 if(n<0)return true;
 if(d==0)return b.lives(w,x);
 auto take=[&](Foe w,Foe x){
  if(w.t<0||w.k==K)return false;
  U opts=b.from(w.t,x.where());
  while(opts){auto v=b.go(pop(opts),w.t);
    if(x.t<0?hold(v,d,n):afterMove(v,x,d,n))return true;
  }
  return false;
 };
 if(take(w,x)||take(x,w))return true;
 if(x.t<0)return waits(b,w.where(),[&](const Home&v){return afterMove(v,w,d,n);});
 for(int dir=0;dir<2;dir++){
  if(forget(x,[&](){return waits(b,w.where(),[&](const Home&v){return afterMove(v,w,d,n);});}))return true;
  swap(w,x);
 }
 return false;
}
bool covers(const Home& b,Foe w,int t,int d,int n){
 if(!((ext(t,b.o|w.where())&~core)))return true;
 if(forget(w,[&](){return b.safe()&&block(b,d,n,t);}))return true;
 return inbound(b,w,t,[&](Foe x){return respond(b.remove(t),w,x,d-1,n-spend(b,t));});
}
bool check(const Home&b,Foe w,int d,int n){
 if(!b.safe(w)||(n>0&&!one(b,w)))return false;
 if(d==1&&n>0)return true;
 return remember(b,40000+n*20000+(1+w.t*6+w.k)*50+25+d,[&](){
  if((w.k!=P||(bit(w.t-8)&~core))&&(!b.safe()||!waits(b,0,[&](const Home&v){return hold(v,d,n); })))return false;
  U opts=w.reach(b.o)&core;
  if(w.k==P)opts=(opts&b.o)|(bit(w.t-8)&~b.o&core);
  while(opts){
    int t=pop(opts);
    if(w.k==K&&b.from(t))continue;
    if(w.k==P&&t<8){for(int k=N;k<=Q;k++)if(!respond(b.remove(t),Foe(t,k),{},d-1,n-spend(b,t)))return false;}
    else if(!respond(b.remove(t),Foe(t,w.k),{},d-1,n-spend(b,t)))return false;
  }
  U targets=core&~b.pc[K]&~w.where(),preferred=Known::priority(b);
  while(targets)if(!covers(b,w,Known::hot(targets,preferred),d,n))return false;
  return true;
 });
}
bool stay(const Home&b,Foe w,int d,int n){
 // A departure is still a non-landing. Protect both empty and occupied phases.
 if(d==1&&n>0)return Known::final(b,w);
 if(!b.safe(w))return false;
 return remember(b,40000+n*20000+(1+w.t*6+w.k)*50+30+d,[&](){
  if(!check(b,w,d,n))return false;
  if(w.k!=K){
   U cap=b.from(w.t);
   while(cap)if(hold(b.go(pop(cap),w.t),d,n))return true;
  }
  return Coverage::shuttle(b,w.where(),[&](const Home&v){return check(v,w,d,n);});
 });
}

bool block(const Home&b,int d,int n,int t){
 if(!(ext(t,b.o)&~core))return true;
 if((b.o&bit(t))&&--n<0)return true;
 if(d==1)return inbound(b,{},t,[&](Foe w){return b.remove(t).lives(w);});
 if(n>=d-1-tail && d<4)return Known::block(b,d,t);
 U cap=b.from(t);
 while(cap)if(hold(b.go(pop(cap),t),d-1,n))return true;
 auto v=b.remove(t);
 U old=core;core&=~bit(t);
 bool ok=waits(v,0,[&](const Home&q){return hold(q,d-1,n);});
 core=old;
 if(!ok && d<=3)ok=inbound(b,{},t,[&](Foe w){return waits(v,w.where(),[&](const Home&q){return stay(q,w,d-1,n);});});
 return ok;
}
bool check(const Home&b,int d,int n){
 if(!b.safe()||(n>0&&!one(b)))return false;
 if(d==1&&n>0)return true;
 return remember(b,20000+n*50+d,[&](){
  U targets=core&~b.pc[K],preferred=Known::priority(b);
  while(targets)if(!block(b,d,n,Known::hot(targets,preferred)))return false;
  return true;
 });
}
bool hold(const Home&b,int d,int n){
 if(!b.safe())return false;
 if(n>=d-tail)return Known::keep(b,d);
 return remember(b,20000+n*50+10+d,[&](){
  return check(b,d,n)&&Coverage::shuttle(b,0,[&](const Home&v){return check(v,d,n);});
 });
}
}
