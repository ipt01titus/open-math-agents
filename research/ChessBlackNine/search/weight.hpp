#pragma once
#include "keep.hpp"
// Two points. Captures cost zero on the a-file, one on the other
// squares of ranks 5 and 6, two on the rest of the upper half.
// Only a landing in the core can capture a black piece after handoff.
namespace Band {
constexpr int price(int t){return t%8==0 ? 0 : (t<16?2:1);}

using Known::remember;

bool hold(const Home&b,int d,int n);
bool block(const Home&b,int d,int n,int t){
 if(!(ext(t,b.o)&~core))return true;
 if((b.o&bit(t))&&(n-=price(t))<0)return true;
 if(d==1)return inbound(b,{},t,[&](Foe w){return b.remove(t).lives(w);});
 if(n>=2*(d-1)&&d<=4)return Known::block(b,d,t);
 U cap=b.from(t);
 while(cap)if(hold(b.go(pop(cap),t),d-1,n))return true;
 auto v=b.remove(t);
 U old=core;core&=~bit(t);
 bool ok=waits(v,0,[&](const Home&q){return hold(q,d-1,n);});
 core=old;
 return ok;
}
// All White moves whose destination lies in the core. Safety already
// covers arbitrary changes outside. No en-passant rights are conceded.
bool check(const Home&b,int d,int n){
 if(!b.safe())return false;
 if(n>1&&!one(b))return false;
 return remember(b,20000+n*50+d,[&](){
  U targets=core&~b.pc[K],preferred=Known::priority(b);
  while(targets)if(!block(b,d,n,Known::hot(targets,preferred)))return false;
  return true;
 });
}
bool hold(const Home&b,int d,int n){
 if(!b.safe())return false;
 if(n>=2*d)return Known::keep(b,d);
 return remember(b,20000+n*50+10+d,[&](){
  return check(b,d,n)&&Coverage::shuttle(b,0,[&](const Home&v){return check(v,d,n);});
 });
}
}
