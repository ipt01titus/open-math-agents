#pragma once
#ifdef MANY_INTRUDERS
#include "extended/arrive3w.hpp"
#else
#include "limited/arrive3w.hpp"
#endif

namespace Watch {
using namespace Arrive;

long long effort=20000000;  // cutoff PER call into the generic solver
struct Outside {
 array<Foe,4> a;
 int n=0;
 Outside add(Foe f)const{
   if(n>=4)abort();
   Outside v=*this;v.a[v.n++]=f;return v;
 }
 Outside remove(int i)const{
   Outside v=*this;
   for(int j=i+1;j<n;j++)v.a[j-1]=a[j];
   --v.n;return v;
 }
 Outside move(int i,int q)const{
   Outside v=*this;v.a[i].t=q;return v;
 }
 int stock()const{int s=0;for(int i=0;i<n;i++)s+=unit(a[i]);return s;}
 U occupied()const{U s=0;for(int i=0;i<n;i++)s|=a[i].where();return s;}
};
int count(int stock,int u){
 switch(u){case 0:return 8;case 1:return stock&3;case 4:return (stock>>2)&3;
 case 16:case 32:case 64:return !!(stock&u);default:abort();}
}
bool valid(const White&z,const Outside&v){
 int s=z.s;
 U seen=0;
 for(int i=0;i<v.n;i++){
   Foe f=v.a[i];
   if(f.t<32||f.t>=64||!unit(f)||(seen&f.where())||!count(s,unit(f)))return false;
   seen|=f.where();s-=unit(f);
 }
 return true;
}
struct Key {
 array<U,13>a{};
 bool operator==(const Key&b)const{return a==b.a;}
};
struct Hash{size_t operator()(const Key&x)const{
 U h=0x9e3779b97f4a7c15ull;for(U u:x.a)h=(h^u)*0xbf58476d1ce4e5b9ull;return h^(h>>32);
}};
unordered_map<Key,bool,Hash> mem;
long tests=0,genTests=0,genHits=0,cuts=0;
Key key(const Home&b,const White&z,int d,const Outside&v,int depth){
 Key k;copy(b.pc,b.pc+6,k.a.begin());
 k.a[6]=core;k.a[7]=z.o;k.a[8]=z.s;k.a[9]=z.n;
 for(int i=0;i<z.n;i++)k.a[10]|=(U(1+6*z.a[i].t+z.a[i].k)<<(8*i));
 k.a[11]=d+8*(min(z.quota,d)+5*(depth+1));
 for(int i=0;i<v.n;i++)k.a[12]|=U(1+6*v.a[i].t+v.a[i].k)<<(9*i);
 return k;
}
template<class F> bool cached(Key k,F f){
 auto it=mem.find(k);if(it!=mem.end())return it->second;
 bool ok=f();if(mem.size()>1000000)mem.clear();mem.emplace(k,ok);return ok;
}
template<class F> bool limited(F f){
 Known::allowance=effort;
 bool ok=f();
 if(Known::allowance==0)++cuts;
 Known::allowance=-1;
 return ok;
}
bool generic(const Home&b,const White&z,int d){
 ++genTests;
 return cached(key(b,z,d,Outside{},-1),[&](){++genHits;return limited([&](){return z.answer(b,d,true);});});
}
// TIGHT_WATCH includes the exactly observed exterior occupants as
// blockers and excludes them as sources of unknown threats. The
// previous, looser variant is reproducible without this flag.
U observed(const Home&b,const White&z,const Outside&v){
#ifdef TIGHT_WATCH
 return b.o|z.o|v.occupied();
#else
 return b.o|z.o;
#endif
}
bool safe(const Home&b,const White&z,const Outside&v){
 if(!valid(z,v))abort();
 White w=z;w.s-=v.stock();
 #ifdef TIGHT_WATCH
 int k=fst(b.pc[K]);U occ=observed(b,z,v),out=~core&~v.occupied();
 for(int i=0;i<w.n;i++)if(w.a[i].reach(occ)&bit(k))return false;
 if((king[k]|pawn[0][k])&out)return false;
 if((w.s&3)&&(jump[k]&out))return false;
 if((w.s&(12|64))&&(rook(k,occ)&out))return false;
 if((w.s&(64|(16<<color(k))))&&(bishop(k,occ)&out))return false;
#else
 if(!w.safe(b))return false;
#endif
 for(int i=0;i<v.n;i++)if(v.a[i].reach(observed(b,z,v))&b.pc[K])return false;
 return true;
}
bool lives(const Home&b,const White&z,const Outside&v){
 if(z.lives(b)||safe(b,z,v))return true;
 if(z.captures(b,[&](const Home&c,const White&w){return safe(c,w,v);}))return true;
 return waits(b,z.o,[&](const Home&c){return safe(c,z,v);});
}
bool reply(const Home&b,const White&z,const Outside&v,int d,int left,bool gen=true);
bool phase(const Home&b,const White&z,const Outside&v,int d,int left){
 if(!safe(b,z,v)||d<=0)return false;
 auto respond=[&](const Home&h,const White&w,const Outside&q,int e){
   return reply(h,w,q,e,left);
 };
 // Handle all uncharged exterior moves. Either the monitored pieces
 // stay where they were or exactly one of them changes its square.
 if(!generic(b,z,d)){
   if(left<=0)return false;
   if(!reply(b,z,v,d,left,false))return false;
   for(int i=0;i<v.n;i++){
     U opts=v.a[i].reach(observed(b,z,v))&~core&~v.occupied();
     while(opts)if(!reply(b,z,v.move(i,pop(opts)),d,left,false))return false;
   }
 }
 auto land=[&](White w,int t,bool promo,const Outside&q){
   Home h=b.remove(t);
   if((b.o&bit(t))&&--w.quota<0)return true;
   if(d==1)return lives(h,w,q);
   if(promo){
     return w.captures(h,[&](const Home&c,const White&k){
       U old=core;core&=~k.o;
       bool ok=limited([&](){return Extend::hold(c,d-1,w.quota);});core=old;return ok;
     });
   }
   return respond(h,w,q,d-1);
 };
 for(int i=0;i<z.n;i++)if(!z.internal(b,i,[&](const White&w,int t,bool promo){
    return land(w,t,promo,v);
 }))return false;
 for(int i=0;i<z.n;i++){
   if(z.a[i].k==P&&!(bit(z.a[i].t-8)&~core))continue;
   White w=z.drop(i,true);
   if(generic(b,w,d))continue;
   if(left<=0)return false;
   Foe f=z.a[i];
   // A departure is not a landing; keep the exact new square when
   // the departing figure is one of the material-limited classes.
   if(unit(f)&&v.n<4){
     U exits=f.reach(observed(b,z,v))&~core&~v.occupied();
     while(exits)if(!respond(b,w,v.add(Foe(pop(exits),f.k)),d))return false;
   }else if(!respond(b,w,v,d))return false;
 }
 U targets=core&~b.pc[K]&~z.o;
 if(d==1)targets&=ext(fst(b.pc[K]),b.o|z.o);
 U preferred=Known::priority(b);
 while(targets){
   int t=(targets&bit(20))?Known::hot(targets,bit(20)):Known::hot(targets,preferred);
   if(!(ext(t,b.o|z.o)&~core))continue;
   if(!z.n&&limited([&](){return Extend::block(b,d,z.quota,t);}))continue;
   if(!z.inbound(b,t,[&](const White&w,int s,bool promo){
     if(promo)return land(w,s,true,v);
     int u=z.s-w.s,other=z.s-v.stock();
     // The arrival may be an unobserved piece of this class.
     bool unobserved=count(other,u);
#ifdef TIGHT_WATCH
     int kind=w.a[w.n-1].k;
     U occ=observed(b,z,v),out=~core&~v.occupied();
     U sources=kind==P?(b.o&bit(s)?pawn[0][s]:bit(s+8)):atk(kind,s,occ);
     unobserved=unobserved&&bool(sources&out);
#endif
     if(unobserved&&!land(w,s,false,v))return false;
     // Or ANY one of the known outer pieces of the correct class.
     for(int i=0;i<v.n;i++){
       Foe f=v.a[i];
       if(unit(f)==u&& (f.reach(observed(b,z,v))&bit(s)))
         if(!land(w,s,false,v.remove(i)))return false;
     }
     return true;
   }))return false;
 }
 return true;
}
Home rootWitness; // written only by a successful top-level conditional reply
int rootFrom=-1,rootTo=-1;
bool reply(const Home&b,const White&z,const Outside&v,int d,int left,bool gen){
 ++tests;
 if(gen&&generic(b,z,d))return true;
 // Empty observation is also legitimate: every exterior threat is arbitrary.
 if(left<=0||z.n>3)return false;
 return cached(key(b,z,d,v,left),[&](){
   auto accept=[&](const Home&c,const White&w){
     bool ok=phase(c,w,v,d,left-1);
     if(ok){rootWitness=c;rootFrom=fst(b.o&~c.o);rootTo=fst(c.o&~b.o);}
     return ok;
   };
   // A defender can trade itself for an EXACTLY observed exterior
   // non-king. Its subsequent exterior location is treated only as
   // a possible blocker; the defender never uses it again. The
   // entire slider path except the last square is in core, because
   // Home::from uses ~core as occupied. The black king stays inside.
   for(int i=0;i<v.n;i++){
     Foe f=v.a[i];
     U from=b.from(f.t,z.o|v.occupied())&~b.pc[K];
     while(from){
       int j=pop(from);Home c=b.remove(j);
       White w=z;w.s-=unit(f);
       if(limited([&](){return w.keep(c,d); })){
         rootWitness=c;rootFrom=j;rootTo=f.t;return true;
       }
     }
   }
   if(z.captures(b,[&](const Home&c,const White&w){return accept(c,w);}))return true;
   if(waits(b,z.o,[&](const Home&c){return accept(c,z);}))return true;
   if(core==half&&!(z.o&0xff000000ULL)){
     U p=b.pc[P]&0xff00;
     while(p){int i=pop(p);if(!((b.o|z.o)&(bit(i+8)|bit(i+16)))&&accept(b.go(i,i+16),z))return true;}
   }
   return false;
 });
}
} // namespace Watch
