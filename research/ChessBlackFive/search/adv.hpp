#pragma once
#include "mix.hpp"
namespace Adv{

using Known::remember;
bool stay(const Home&b,Foe w,int d,int n);
template<class F> bool forget(Foe w,F act){
 U save=core;core&=~w.where();bool result=act();core=save;return result;
}
bool afterMove(const Home&b,Foe w,int d,int n){
 if(!b.safe(w))return false;
 if(forget(w,[&](){return Mix::win(b,d,n);}))return true;
 if(d==1)return Known::final(b,w);
 return stay(b,w,d,n);
}
bool respond(const Home& b,Foe w,Foe x,int d,int n){
 if(n<0)return d==1?b.lives(w,x):Fixed::respond(b,w,x,d-1);
 auto take=[&](Foe w,Foe x){
  if(w.t<0||w.k==K)return false;
  U opts=b.from(w.t,x.where());
  while(opts){auto v=b.go(pop(opts),w.t);
    if(x.t<0?Mix::win(v,d,n):afterMove(v,x,d,n))return true;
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
 if(forget(w,[&](){return b.safe()&&Mix::block(b,d,n,t);}))return true;
 return inbound(b,w,t,[&](Foe x){return respond(b.remove(t),w,x,d-1,n-Mix::spend(b,t));});
}
bool check(const Home&b,Foe w,int d,int n){
 if(!one(b,w))return false;
 return remember(b,40000+n*20000+(1+w.t*6+w.k)*50+25+d,[&](){
  if((w.k!=P||(bit(w.t-8)&~core))&&(!b.safe()||!waits(b,0,[&](const Home&v){return Mix::win(v,d,n); })))return false;
  U opts=w.reach(b.o)&core;
  if(w.k==P)opts=(opts&b.o)|(bit(w.t-8)&~b.o&core);
  while(opts){
    int t=pop(opts);
    if(w.k==K&&b.from(t))continue;
    if(w.k==P&&t<8){for(int k=N;k<=Q;k++)if(!respond(b.remove(t),Foe(t,k),{},d-1,n-Mix::spend(b,t)))return false;}
    else if(!respond(b.remove(t),Foe(t,w.k),{},d-1,n-Mix::spend(b,t)))return false;
  }
  U targets=core&~b.pc[K]&~w.where(),preferred=Known::priority(b);
  while(targets)if(!covers(b,w,Known::hot(targets,preferred),d,n))return false;
  return true;
 });
}
bool stay(const Home&b,Foe w,int d,int n){
 if(!b.safe(w))return false;
 return remember(b,40000+n*20000+(1+w.t*6+w.k)*50+30+d,[&](){
  if(!check(b,w,d,n))return false;
  if(w.k!=K){
   U cap=b.from(w.t);
   while(cap)if(Mix::win(b.go(pop(cap),w.t),d,n))return true;
  }
  return Coverage::shuttle(b,w.where(),[&](const Home&v){return check(v,w,d,n);});
 });
}

bool block(const Home&b,int d,int n,int t){
 if(Mix::block(b,d,n,t))return true;
 return inbound(b,{},t,[&](Foe x){
  bool yes=respond(b.remove(t),x,{},d-1,n-Mix::spend(b,t));
  cerr<<"pnbrqk"[x.k]<<" "<<t<<" "<<yes<<" "<<clock()*1./CLOCKS_PER_SEC<<endl;return yes;
 });
}
}
