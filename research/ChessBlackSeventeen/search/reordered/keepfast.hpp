#pragma once
#include "fast.hpp"
namespace Known{
using Coverage::shuttle;
string sq(int i){string s="a1";s[0]+=i%8;s[1]+=i/8;return s;}
U priority(const Home&b){return jump[fst(b.pc[K])]|(ext(fst(b.pc[K]),b.o)&0xffff);}
int hot(U &u,U p){U v=u&p;if(!v)return pop(u);int i=fst(v);u&=~bit(i);return i;}
// Exact compact key. Every black piece stays on ranks five through
// eight, and Home.o is their union. code=0 denotes a vacant slot.
// Two adjacent entries per bucket improve reuse. Never trust a hash
// match alone. A false result may also be cached (pessimistic).
struct Stored {
 uint32_t pc[6], z;
 int code;
};
vector<Stored> cache(1<<23);
long long allowance = -1;
long calls[50],miss[50],yes[50];
template<class F> bool remember(const Home&b,int d,F f){
 // A cutoff is a pessimistic failure, never an acceptance.
 if(allowance==0)return false;
 if(allowance>0)--allowance;
 int id=d%50;
 ++calls[id];
 if((b.o|core)>>32)abort();
 size_t h=H{}(Key{b,core,d});
 auto &a=cache[(h&(cache.size()/2-1))*2];
 auto &c=cache[&a-cache.data()+1];
 auto eq=[&](const Stored&s){
    if(abs(s.code)!=d+1||s.z!=core)return false;
    for(int i=0;i<6;++i)if(b.pc[i]!=s.pc[i])return false;
    return true;
 };
 if(eq(a))return a.code>0;
 if(eq(c))return c.code>0;
 ++miss[id];
 bool ok=f();yes[id]+=ok;
 // A failed search interrupted by a cutoff is not a permanent cache entry.
 if(!ok&&allowance==0)return false;
 auto &slot= a.code==0?a:c.code==0?c:(h>>32)&1?a:c;
 slot.z=core;slot.code=ok?d+1:-d-1;
 for(int i=0;i<6;++i)slot.pc[i]=b.pc[i];
 return ok;
}
bool keep(const Home&b,int d);
bool final(const Home&b,Foe w){
 return remember(b,(1+w.t*6+w.k)*50+8,[&](){
  return one(b)&&one(b,w)&&shuttle(b,w.where(),[&](const Home&other){return one(other)&&one(other,w);});
 });
}
bool single(const Home&b,int t){
 if(!(ext(t,b.o)&~core))return true;
 U exits=b.from(t);
 while(exits)if(keep(b.go(pop(exits),t),1))return true;
 auto after=b.remove(t);
 if(inbound(b,{},t,[&](Foe x){return waits(after,x.where(),[&](const Home&v){return final(v,x);});}))return true;
 U old=core;core&=~bit(t);
 bool ok=waits(after,0,[&](const Home&v){return keep(v,1);});
 core=old;return ok;
}
bool lastAfter(const Home&b,Foe f){
 if(f.t<0)return keep(b,1);
 if(final(b,f))return true;
 U old=core;core&=~bit(f.t);bool ok=keep(b,1);core=old;return ok;
}
bool reply(const Home&b,Foe w,Foe x={}){
 auto take=[&](Foe a,Foe c){
  if(a.t<0||a.k==K)return false;
  U opts=b.from(a.t,c.where());
  while(opts)if(lastAfter(b.go(pop(opts),a.t),c))return true;
  return false;
 };
 if(take(w,x)||take(x,w))return true;
 if(x.t<0)return waits(b,w.where(),[&](const Home&v){return lastAfter(v,w);});
 for(int dir=0;dir<2;dir++){
  U old=core;core&=~w.where();
  bool ok=waits(b,x.where(),[&](const Home&v){return lastAfter(v,x);});
  core=old;if(ok)return true;swap(w,x);
 }
 return false;
}
bool watch(const Home&b,Foe w){
 if(!one(b,w))return false;
 if(!b.safe()||!waits(b,0,[&](const Home&v){return keep(v,2);}))return false;
 U opts=w.reach(b.o)&core;
 if(w.k==P)opts=(opts&b.o)|(bit(w.t-8)&~b.o&core);
 while(opts){
  int t=pop(opts);
  if(w.k==K&&b.from(t))continue;
  if(w.k==P&&t<8){for(int k=N;k<=Q;k++)if(!reply(b.remove(t),Foe(t,k)))return false;}
  else if(!reply(b.remove(t),Foe(t,w.k)))return false;
 }
 U targets=core&~b.pc[K]&~w.where();U p=priority(b);
 while(targets){int t=hot(targets,p);
   if(!(ext(t,b.o|w.where())&~core))continue;
   if(!inbound(b,w,t,[&](Foe x){return reply(b.remove(t),w,x);}))return false;
 }
 return true;
}
bool retained(const Home&b,Foe w){
 return remember(b,(1+w.t*6+w.k)*50+7,[&](){
  return watch(b,w)&&shuttle(b,w.where(),[&](const Home&v){return watch(v,w);});
 });
}
bool block(const Home&b,int d,int t){
 if(!(ext(t,b.o)&~core))return true;
 if(d==2)return single(b,t);
 U exits=b.from(t);
 while(exits)if(keep(b.go(pop(exits),t),d-1))return true;
 auto after=b.remove(t);
 U old=core;core&=~bit(t);
 bool ok=waits(after,0,[&](const Home&v){return keep(v,d-1);});
 core=old;
 if(!ok&&d==3)ok=inbound(b,{},t,[&](Foe w){
  return waits(after,w.where(),[&](const Home&v){return retained(v,w);});
 });
 return ok;
}
bool check(const Home&b,int d){
 if(!one(b))return false;
 if(d==1)return true;
 return remember(b,d+10,[&](){
  U targets=core&~b.pc[K],preferred=priority(b);
  while(targets)if(!block(b,d,hot(targets,preferred)))return false;
  return true;
 });
}
bool keep(const Home&b,int d){
 if(!b.safe())return false;
 return remember(b,d,[&](){
  return check(b,d)&&shuttle(b,0,[&](const Home&v){return check(v,d);});
 });
}
}
