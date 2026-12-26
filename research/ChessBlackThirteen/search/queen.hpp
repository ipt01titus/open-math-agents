#pragma once
#include "arrive3w.hpp"
namespace Queen {
using namespace Arrive;
// At most the original queen is on the outside, at an observed square.
// Other exterior pieces remain arbitrary, with the original inventory
// as an upper bound. The old solver is always a valid fallback.
struct Key {
 array<U,12> a{};
 bool operator==(const Key&b)const{return a==b.a;}
};
struct Hash{size_t operator()(const Key&x)const{
 U h=0x9e3779b97f4a7c15ull;for(U u:x.a)h=(h^u)*0xbf58476d1ce4e5b9ull;return h^(h>>32);
}};
unordered_map<Key,bool,Hash> mem;
long tests=0,genTests=0,genHits=0,conditioned=0;
Key key(const Home&b,const White&z,int d,int q,int left){
 Key k;copy(b.pc,b.pc+6,k.a.begin());
 k.a[6]=core;k.a[7]=z.o;k.a[8]=z.s;k.a[9]=z.n;
 for(int i=0;i<z.n;i++)k.a[10]|=(U(1+6*z.a[i].t+z.a[i].k)<<(8*i));
 k.a[11]=U(1+q)+128*(d+8*(min(z.quota,d)+5*(1+left)));
 return k;
}
template<class F> bool cached(Key k,F f){
 auto it=mem.find(k);if(it!=mem.end())return it->second;
 bool ok=f();if(mem.size()>2000000)mem.clear();mem.emplace(k,ok);return ok;
}
bool generic(const Home&b,const White&z,int d){
 ++genTests;
 return cached(key(b,z,d,-1,-1),[&](){++genHits;return z.answer(b,d,true);});
}
bool safe(const Home&b,const White&z,int q){
 if(q<0||q>=64||(core&bit(q))||!(z.s&64))abort();
 White v=z;v.s-=64;
 return v.safe(b)&&!(Foe(q,Q).reach(b.o|z.o)&b.pc[K]);
}
bool lives(const Home&b,const White&z,int q){
 if(z.lives(b)||safe(b,z,q))return true;
 if(z.captures(b,[&](const Home&c,const White&w){return safe(c,w,q);}))return true;
 return waits(b,z.o,[&](const Home&c){return safe(c,z,q);});
}
bool reply(const Home&b,const White&z,int q,int d,int left,bool gen=true);
bool phase(const Home&b,const White&z,int q,int d,int left){
 if(!safe(b,z,q)||d<=0)return false;
 // Other exterior moves and moves by the known queen inside the
 // exterior. Try a uniform answer once rather than all these cases.
 if(!generic(b,z,d)){
   if(left<=0)return false;
   if(!reply(b,z,q,d,left,false))return false;
   U opts=Foe(q,Q).reach(b.o|z.o)&~core;
   while(opts)if(!reply(b,z,pop(opts),d,left,false))return false;
 }
 auto land=[&](const White&v,int t,bool promo,bool queenMoves){
   Home h=b.remove(t);
   White w=v;
   if((b.o&bit(t))&&--w.quota<0)return true;
   if(d==1)return queenMoves?w.lives(h):lives(h,w,q);
   if(promo){
     // Exactly as in White::phase. No pre-promotion material ledger
     // may be used for subsequent turns.
     return v.captures(h,[&](const Home&c,const White&k){
       U old=core;core&=~k.o;
       bool ok=Extend::hold(c,d-1,w.quota);core=old;return ok;
     });
   }
   if(queenMoves)return generic(h,w,d-1);
   return reply(h,w,q,d-1,left);
 };
 for(int i=0;i<z.n;i++)if(!z.internal(b,i,[&](const White&v,int t,bool promo){
    return land(v,t,promo,false);
 }))return false;
 for(int i=0;i<z.n;i++){
   // As in the original sufficient rule: allow any departure except
   // a pawn whose only possible quiet exit is still in the core.
   if(z.a[i].k==P&&!(bit(z.a[i].t-8)&~core))continue;
   if(!reply(b,z.drop(i,true),q,d,left))return false;
 }
 U targets=core&~b.pc[K]&~z.o;
 if(d==1)targets&=ext(fst(b.pc[K]),b.o|z.o);
 U qr=Foe(q,Q).reach(b.o|z.o),preferred=Known::priority(b);
 while(targets){
   int t=(targets&bit(20))?Known::hot(targets,bit(20)):Known::hot(targets,preferred);
   if(!(ext(t,b.o|z.o)&~core))continue;
   if(!z.n&&Extend::block(b,d,z.quota,t))continue;
   if(!z.inbound(b,t,[&](const White&v,int s,bool promo){
     bool qm=!promo && (v.s&64)==0; // original Q leaves the reserve
     if(qm&&!(qr&bit(t)))return true;
     return land(v,s,promo,qm);
   }))return false;
 }
 return true;
}
bool reply(const Home&b,const White&z,int q,int d,int left,bool gen){
 ++tests;
 if(gen&&generic(b,z,d))return true;
 if(left<=0||z.n>3)return false;
 return cached(key(b,z,d,q,left),[&](){
   auto accept=[&](const Home&c,const White&w){
     return phase(c,w,q,d,left-1);
   };
   if(z.captures(b,[&](const Home&c,const White&w){return accept(c,w);}))return true;
   if(waits(b,z.o,[&](const Home&c){return accept(c,z);}))return true;
   if(core==half&&!(z.o&0xff000000ULL)){
     U p=b.pc[P]&0xff00;
     while(p){int i=pop(p);if(!((b.o|z.o)&(bit(i+8)|bit(i+16)))&&accept(b.go(i,i+16),z))return true;}
   }
   return false;
 });
}
} // namespace Queen
