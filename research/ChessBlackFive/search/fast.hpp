#pragma once
#include "rules.hpp"
#include "fastlocal.hpp"
using namespace Shell;
using namespace std;
namespace Coverage {
// Every out-of-core move leaves the local board unchanged. Shuttle
// between two positions that can each withstand the remaining entries.
template<class F> bool shuttle(const Home&b, U w, F works){
 U pieces=b.o&~b.pc[P];
 while(pieces){
  int from=pop(pieces); U quiet=b.quiet(from,w);
  while(quiet){
   int to=pop(quiet); auto other=b.go(from,to);
   // No castling, double pawn, or ep moves. Reverse is an ordinary move.
   if((other.quiet(to,w)&bit(from))&&works(other))return true;
  }
 }
 return false;
}
bool hold(const Home&b,int d);
bool last(const Home&b,Foe w){
 return one(b)&&one(b,w)&&shuttle(b,w.where(),[&](const Home&other){return one(other)&&one(other,w);});
}
bool accept(const Home&b,int d,int t){
 if(!(ext(t,b.o)&~core))return true;
 U exits=b.from(t);
 while(exits)if(hold(b.go(pop(exits),t),d-1))return true;
 auto after=b.remove(t);
 if(d==2&&inbound(b,{},t,[&](Foe x){
    return waits(after,x.where(),[&](const Home&v){return last(v,x);});
   }))return true;
 U old=core;core&=~bit(t);
 bool ok=waits(after,0,[&](const Home&v){return hold(v,d-1);});
 core=old;return ok;
}
bool ok(const Home&b,int d){
 if(!b.safe())return false;
 if(!one(b))return false; if(d==1)return true;
 U targets=core&~b.pc[K];
 U bad=targets&(jump[fst(b.pc[K])]|(ext(fst(b.pc[K]),b.o)&0xffff));targets&=~bad; while(bad)if(!accept(b,d,pop(bad)))return false; 
 while(targets)if(!accept(b,d,pop(targets)))return false;
 return true;
}
bool hold(const Home&b,int d){
 if(!b.safe())return false;
 Key key{b,core,d};
 auto&slot=memo.a[H{}(key)&(memo.a.size()-1)];
 if(slot.key==key)return slot.value;
 bool yes=ok(b,d)&&shuttle(b,0,[&](const Home&v){return ok(v,d);});
 ++memo.count;slot={key,yes};return yes;
}
}
