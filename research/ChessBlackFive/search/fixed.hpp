#pragma once
#include "keep.hpp"
namespace Fixed{
using Known::keep;
using Known::remember;
bool stay(const Home&b,Foe w,int d);
template<class F> bool forget(Foe w,F act){
 U save=core;core&=~w.where();bool result=act();core=save;return result;
}
bool afterMove(const Home&b,Foe w,int d){
 if(!b.safe(w))return false;
 if(forget(w,[&](){return keep(b,d);}))return true;
 if(d<=2)return d==1?Known::final(b,w):Known::retained(b,w);
 return stay(b,w,d);
}
bool respond(const Home& b,Foe w,Foe x,int d){
 auto take=[&](Foe w,Foe x){
  if(w.t<0||w.k==K)return false;
  U opts=b.from(w.t,x.where());
  while(opts){auto v=b.go(pop(opts),w.t);
    if(x.t<0?keep(v,d):afterMove(v,x,d))return true;
  }
  return false;
 };
 if(take(w,x)||take(x,w))return true;
 if(x.t<0)return waits(b,w.where(),[&](const Home&v){return afterMove(v,w,d);});
 for(int dir=0;dir<2;dir++){
  if(forget(x,[&](){return waits(b,w.where(),[&](const Home&v){return afterMove(v,w,d);});}))return true;
  swap(w,x);
 }
 return false;
}
bool covers(const Home& b,Foe w,int t,int d){
 if(!((ext(t,b.o|w.where())&~core)))return true;
 if(forget(w,[&](){return b.safe()&&Known::block(b,d,t);}))return true;
 return inbound(b,w,t,[&](Foe x){return respond(b.remove(t),w,x,d-1);});
}
bool check(const Home&b,Foe w,int d){
 if(!one(b,w))return false;
 return remember(b,(1+w.t*6+w.k)*50+25+d,[&](){
  if((w.k!=P||(bit(w.t-8)&~core))&&(!b.safe()||!waits(b,0,[&](const Home&v){return keep(v,d); })))return false;
  U opts=w.reach(b.o)&core;
  if(w.k==P)opts=(opts&b.o)|(bit(w.t-8)&~b.o&core);
  while(opts){
    int t=pop(opts);
    if(w.k==K&&b.from(t))continue;
    if(w.k==P&&t<8){for(int k=N;k<=Q;k++)if(!respond(b.remove(t),Foe(t,k),{},d-1))return false;}
    else if(!respond(b.remove(t),Foe(t,w.k),{},d-1))return false;
  }
  U targets=core&~b.pc[K]&~w.where(),preferred=Known::priority(b);
  while(targets)if(!covers(b,w,Known::hot(targets,preferred),d))return false;
  return true;
 });
}
bool stay(const Home&b,Foe w,int d){
 if(!b.safe(w))return false;
 return remember(b,(1+w.t*6+w.k)*50+30+d,[&](){
  if(!check(b,w,d))return false;
  if(w.k!=K){
   U cap=b.from(w.t);
   while(cap)if(keep(b.go(pop(cap),w.t),d))return true;
  }
  return Coverage::shuttle(b,w.where(),[&](const Home&v){return check(v,w,d);});
 });
}
}

