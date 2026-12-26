#pragma once
#include "phase19.hpp"

// Finite coinductive proof search. Only an entirely successful root
// is a certificate. On failure roll back ALL tentative phase nodes
// created since entering that branch. Back edges never populate the
// prior independent generic cache.
namespace WaitGraph {
using namespace B7Event;
using Watch::Outside;
using Watch::key;
using Watch::valid;
using Watch::safe;
using Watch::generic;
using Watch::observed;
// Some Black men can have left the model via actual exterior captures.
// They are never used again, but White may capture them with a pawn.
// Treat diagonal lower destinations even on an otherwise empty square
// as possible, in addition to the usual pawn pushes.
U outer_waits(Foe f,U occ){
 U q=Watch::lower_waits(f,occ);
 if(f.k==P)q|=pawn[1][f.t]&~core&~occ;
 return q;
}
using Watch::observed_entry;
using Watch::lives;
using Watch::limited;
using Watch::count;
using Key=Watch::Key;
using Hash=Watch::Hash;
unordered_map<Key,int,Hash> assumed;
vector<Key> trail;
long long visits=0,limit=2500,edges=0,cycles=0;
int active=0,depthLimit=32;
bool stopped=false;
int rootFrom=-1,rootTo=-1;
bool phase(const Home&b,const White&z,const Outside&v,int d);
bool reply(const Home&b,const White&z,const Outside&v,int d,bool gen=true);

void rollback(size_t n) {
 while(trail.size()>n){assumed.erase(trail.back());trail.pop_back();}
}
bool present(const Home&b,const White&z,const Outside&v,int d){
 return assumed.count(key(b,z,d,v,0));
}
bool events(const Home&b,const White&z,const Watch::Outside&v,int d){
 if(!Watch::safe(b,z,v)||d<=0)return false;
 auto respond=[&](const Home&h,const White&w,const Outside&q,int e){
   return !stopped && WaitGraph::reply(h,w,q,e);
 };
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
   if(z.a[i].k==P&&(core==half||!(bit(z.a[i].t-8)&~core)))continue;
   White w=z.drop(i,true);
   if(generic(b,w,d))continue;
   Foe f=z.a[i];
   // A departure is not a landing; keep the exact new square when
   // the departing figure is one of the material-limited classes.
   if(unit(f)&&v.n<16){
     U exits=f.reach(observed(b,z,v))&~core&~v.occupied();
     while(exits)if(!respond(b,w,v.add(Foe(pop(exits),f.k)),d))return false;
   }else if(!respond(b,w,v.clear_deny(),d))return false;
 }
 U targets=core&~b.pc[K]&~z.o;
 // Do NOT prune last arrivals by their destination when observations
 // are used: an observed outer blocker can leave its square and
 // uncover a slider attack even when the arrival does not check.
 // The generic White::phase rule is valid only without such blockers.
#ifdef LEGACY_LAST_TARGETS
 if(d==1)targets&=ext(fst(b.pc[K]),b.o|z.o);
#else
 // Even when a source is not an attacker, it might be a critical blocker.
 // If ANY observed source lies on an open slider ray, enumerate every arrival.
 // All other sources were either abstractly empty or could not open a ray.
 // (The full-half model has no black en passant target on a lower arrival.)
 int kingSq=fst(b.pc[K]);U occ0=observed(b,z,v);
 U blockers=(rook(kingSq,occ0)|bishop(kingSq,occ0))&v.occupied();
 #ifndef NO_LAST_PRUNE
 if(d==1&&!blockers)targets&=ext(kingSq,b.o|z.o);
#endif
#endif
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
     unobserved=unobserved&&bool(sources&out&v.allowed(kind,s));
#endif
     if(w.a[w.n-1].k==P){
       if(v.unknownPawns==0)unobserved=false;
       if(unobserved){Outside q=v;if(q.unknownPawns>0)--q.unknownPawns;
         if(!land(w,s,false,q))return false;}
     }else if(unobserved&&!land(w,s,false,v)){
       U occ=observed(b,z,v),out=~core&~v.occupied();
       U sources=atk(kind,s,occ)&out&v.allowed(kind,s);
       while(sources){int a=pop(sources);Outside exact=v;
         for(int c:{N,R,B,Q})exact=exact.forbid(c,a);
         if(!land(w,s,false,exact))return false;
       }
     }
     // Or ANY one of the known outer pieces of the correct class.
     for(int i=0;i<v.n;i++){
       Foe f=v.a[i];
       if(observed_entry(f,s,w.a[w.n-1].k,observed(b,z,v),b))
         if(!land(w,s,false,v.remove(i)))return false;
     }
     return true;
   }))return false;
 }
 // Handle all uncharged exterior moves. Either the monitored pieces
 // stay where they were or exactly one of them changes its square.
 if(!generic(b,z,d)){
   if(!WaitGraph::reply(b,z,v.clear_deny(),d,false))return false;
   for(int i=0;i<v.n;i++){
     U opts=outer_waits(v.a[i],observed(b,z,v));
     while(opts)if(!WaitGraph::reply(b,z,v.move(i,pop(opts)).clear_deny(),d,false))return false;
   }
 }
 return true;
}

bool phase(const Home&b,const White&z,const Outside&v,int d){
 if(stopped||d<=0)return false;
 Key k=key(b,z,d,v,0);
 if(assumed.count(k)){++cycles;return true;}
 if(!safe(b,z,v))return false;
 if(++visits>limit){stopped=true;return false;}
 if(active>=depthLimit)return false;
 size_t n=trail.size();
 assumed.emplace(k,n);trail.push_back(k);++active;
 bool ok=events(b,z,v,d);
 --active;
 if(!ok)rollback(n);
 return ok;
}

bool reply(const Home&b,const White&z,const Outside&v,int d,bool gen){
 if(stopped||d<=0||z.n+d>6)return false;
 ++edges;
 struct Candidate{Home b;White w;int f,t;};
 vector<Candidate> a;
 auto add=[&](const Home&c,const White&w){
   if(!safe(c,w,v))return false;
   int f=fst(b.o&~c.o),t=fst(c.o&~b.o);
   if(t>=64){U changed=0;for(int z=0;z<6;z++)changed|=b.pc[z]^c.pc[z];t=fst(changed&c.o);}
   a.push_back({c,w,f,t});return false;
 };
 z.captures(b,add);
 waits(b,z.o,[&](const Home&c){return add(c,z);});
 if(core==half&&!(z.o&0xff000000ULL)){
   U p=b.pc[P]&0xff00;
   while(p){int i=pop(p);if(!((b.o|z.o)&(bit(i+8)|bit(i+16))))add(b.go(i,i+16),z);}
 }
 // Prefer a back-edge to an already assumed White-to-move state.
 for(auto &c:a)if(present(c.b,c.w,v,d)){
   ++cycles;rootFrom=c.f;rootTo=c.t;return true;
 }
 if(gen&&generic(b,z,d)){rootFrom=rootTo=-1;return true;}
 for(int i=0;i<v.n;i++){
   Foe f=v.a[i];
   U from=b.from(f.t,z.o|v.occupied())&~b.pc[K];
   while(from){int j=pop(from);Home c=b.remove(j);
     White w=z;w.s-=unit(f);
     if(limited([&](){return w.keep(c,d); })){
       rootFrom=j;rootTo=f.t;return true;
     }
     Outside after=v.remove(i);
     for(int k:{N,R,B,Q})after=after.forbid(k,f.t);
     // Keep the remaining exact White observations. The Black capturer
     // is conservatively discarded, not used as a blocker or later mover.
     if(WaitGraph::phase(c,w,after,d)){
       rootFrom=j;rootTo=f.t;return true;
     }
   }
 }
 for(auto &c:a){
   if(stopped)return false;
   if(WaitGraph::phase(c.b,c.w,v,d)){rootFrom=c.f;rootTo=c.t;return true;}
 }
 return false;
}
} // namespace WaitGraph
