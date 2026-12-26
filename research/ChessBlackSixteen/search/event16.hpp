#pragma once
#define LATE_OMITTED
#include "watch16.hpp"
namespace B7Event {
using namespace Arrive;
struct State { Home b; White w; int d=5; Watch::Outside known; };
State root(int k,int rook=1,int phase=0){
  if(k!=R&&k!=Q)abort();
  Home b=setup(phase);int i=phase?2:0;
  b=b.remove(9);
  White w=White{}.add({9,k},true);w.quota=3;
  if(rook>=0){
    if(!(b.quiet(i,w.o)&bit(rook)))abort();
    b=b.go(i,rook);
  }
  return {b,w,5,{}};
}
// op=0 unchanged core, 1 internal landing, 2 new inbound,
// 3 definite departure, 4 ambiguous departure.
State event(int k,int op,int u,int x,int rook=1){
  State s=root(k,rook);
  if(op==0)return s;
  if(op==3||op==4){
    Foe f=s.w.a[0];
    if(op==3){
      if(u<32||u>=64||!(f.reach(s.b.o|s.w.o)&bit(u)))abort();
      s.known=s.known.add(Foe(u,k));
    }
    s.w=s.w.drop(0,true);
    return s;
  }
  bool seen=false;White w;
  auto visit=[&](White r,int t,bool prom){
    if(t==u&&!prom&&r.a[r.n-1].k==x){w=r;seen=true;return false;}
    return true;
  };
  if(op==1)s.w.internal(s.b,0,visit);
  else if(op==2)s.w.inbound(s.b,u,visit);
  else abort();
  if(!seen)abort();
  w.quota-=!!(s.b.o&bit(u));
  s.b=s.b.remove(u);s.w=w;s.d--;
  return s;
}
}
