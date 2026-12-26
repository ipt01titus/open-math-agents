#pragma once
#include "phase19.hpp"
#include <unordered_set>

// Finite coinductive proof search. Only an entirely successful root
// is a certificate. On failure roll back ALL tentative phase nodes
// created since entering that branch. Back edges never populate the
// prior independent generic cache.
namespace WaitGraph {
using namespace B7Event;
using Watch::Outside;
using Watch::key;
using Watch::valid;
// Active exterior Black men are retained exactly and can later return
// to the upper half or capture another observed enemy. Only generic
// handoff may forget these men; it can never return into this graph.
Home plain(Home b){U out=b.o&~core;while(out)b=b.remove(pop(out));return b;}
using Watch::observed;
bool safe(const Home&b,const White&z,const Outside&v){
 if(!Watch::valid(z,v)||(b.o&v.occupied()))abort();
 White w=z;w.s-=v.stock();
 int k=fst(b.pc[K]);U occ=observed(b,z,v),out=~core&~v.occupied()&~b.o;
 for(int i=0;i<w.n;i++)if(w.a[i].reach(occ)&bit(k))return false;
 if((king[k]|(v.unknownPawns!=0?pawn[0][k]:0))&out)return false;
 if((w.s&3)&&(jump[k]&out&v.allowed(N,k)))return false;
 if((w.s&12)&&(rook(k,occ)&out&v.allowed(R,k)))return false;
 if((w.s&64)&&(rook(k,occ)&out&v.allowed(Q,k)))return false;
 if((w.s&(16<<color(k)))&&(bishop(k,occ)&out&v.allowed(B,k)))return false;
 if((w.s&64)&&(bishop(k,occ)&out&v.allowed(Q,k)))return false;
 for(int i=0;i<v.n;i++)if(v.a[i].reach(occ)&bit(k))return false;
 return true;
}
bool generic(const Home&b,const White&z,int d){return Watch::generic(plain(b),z,d);}
U outer_waits(Foe f,const Home&b,const White&z,const Outside&v){
 U occ=observed(b,z,v);
 if(f.k!=P)return f.reach(occ)&~core&~v.occupied();
 return Watch::lower_waits(f,occ)|(pawn[1][f.t]&~core&b.o);
}
using Watch::observed_entry;

using Watch::limited;
using Watch::count;
bool activeLives(const Home&b,const White&z,const Outside&v){
 if(WaitGraph::safe(b,z,v))return true;
 if(z.captures(b,[&](const Home&c,const White&w){return WaitGraph::safe(c,w,v);}))return true;
 if(waits(b,z.o,[&](const Home&c){return WaitGraph::safe(c,z,v);}))return true;
 for(int i=0;i<v.n;i++){
   Foe f=v.a[i];
   U from=b.from(f.t,z.o|v.occupied())&~b.pc[K];
   while(from){int j=pop(from);if(b.at(j)==P&&f.t>=56)continue;
     White w=z;w.s-=unit(f);
     if(WaitGraph::safe(b.go(j,f.t),w,v.remove(i)))return true;
   }
 }
 return Watch::lives(plain(b),z,v);
}
using Key=Watch::Key;
using Hash=Watch::Hash;
unordered_map<Key,int,Hash> assumed;
unordered_set<Key,Hash> failed;
vector<Key> trail;
long long visits=0,limit=2500,edges=0,cycles=0;
long long deadline=LLONG_MAX,perRoot=150000;
int filterFrom=-1,filterTo=-1;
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
 if(!WaitGraph::safe(b,z,v)||d<=0)return false;
 auto respond=[&](const Home&h,const White&w,const Outside&q,int e){
   return !stopped && WaitGraph::reply(h,w,q,e);
 };
 auto land=[&](White w,int t,bool promo,const Outside&q){
   Home h=b.remove(t);
   if((b.o&bit(t))&&--w.quota<0)return true;
   if(d==1)return activeLives(h,w,q);
   if(promo){
     return w.captures(h,[&](const Home&c,const White&k){
       U old=core;core&=~k.o;
       bool ok=limited([&](){return Extend::hold(plain(c),d-1,w.quota);});core=old;return ok;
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
   U exits=f.reach(observed(b,z,v))&~core&~v.occupied();
   while(exits){
     int dst=pop(exits);Outside q=v.clear_deny();
     if(unit(f))q=q.add(Foe(dst,f.k));
     // A departure can capture a known BLACK exterior man.
     if(!respond(b.remove(dst),w,q,d))return false;
   }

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
   if(!z.n&&limited([&](){return Extend::block(plain(b),d,z.quota,t);}))continue;
   if(!z.inbound(b,t,[&](const White&w,int s,bool promo){
     if(promo)return land(w,s,true,v);
     int u=z.s-w.s,other=z.s-v.stock();
     // The arrival may be an unobserved piece of this class.
     bool unobserved=count(other,u);
#ifdef TIGHT_WATCH
     int kind=w.a[w.n-1].k;
     U occ=observed(b,z,v),out=~core&~v.occupied()&~b.o;
     U sources=kind==P?(b.o&bit(s)?pawn[0][s]:bit(s+8)):atk(kind,s,occ);
     unobserved=unobserved&&bool(sources&out&v.allowed(kind,s));
#endif
     if(w.a[w.n-1].k==P){
       if(v.unknownPawns==0)unobserved=false;
       if(unobserved){Outside q=v;if(q.unknownPawns>0)--q.unknownPawns;
         if(!land(w,s,false,q))return false;}
     }else if(unobserved&&!land(w,s,false,v)){
       U occ=observed(b,z,v),out=~core&~v.occupied()&~b.o;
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
   // An unobserved outside White man can capture at most one known
   // exterior Black man on a lower move. Its new type/location are
   // conservatively not constrained.
   U blackOut=b.o&~core;
   while(blackOut)if(!respond(b.remove(pop(blackOut)),z,v.clear_deny(),d))return false;
   for(int i=0;i<v.n;i++){
     U opts=outer_waits(v.a[i],b,z,v);
     while(opts){int dst=pop(opts);
       if(!WaitGraph::reply(b.remove(dst),z,v.move(i,dst).clear_deny(),d,false))return false;
     }
   }
 }
 return true;
}

bool phase(const Home&b,const White&z,const Outside&v,int d){
 if(stopped||d<=0)return false;
 Key k=key(b,z,d,v,0);
 if(assumed.count(k)){++cycles;return true;}
 if(!WaitGraph::safe(b,z,v))return false;
 if(failed.size()>400000)failed.clear();
 if(failed.count(k))return false;
 if(visits>=limit){stopped=true;return false;}
 if(++visits>deadline)return false;
 if(active>=depthLimit){failed.insert(k);return false;}
 // A generic independent hold is itself a complete proof of this
 // White-to-move node, even with no exterior observations.
 Home h=plain(b);
 if(Watch::cached(key(h,z,d,Outside{},-3),[&](){return limited([&](){return z.keep(h,d);});}))return true;
 size_t n=trail.size();
 assumed.emplace(k,n);trail.push_back(k);++active;
 bool ok=events(b,z,v,d);
 --active;
 if(!ok){rollback(n);if(!stopped&&visits<=deadline)failed.insert(k);}
 return ok;
}

bool reply(const Home&b,const White&z,const Outside&v,int d,bool gen){
 if(stopped||d<=0||z.n+d>6)return false;
 ++edges;
 auto allowed=[&](int f,int t){return active!=0||filterFrom<0||(f==filterFrom&&t==filterTo);};
 auto attempt=[&](const Home&c,const White&w,const Outside&q,int f,int t){
   if(!allowed(f,t))return false;
   long long old=deadline;bool isRoot=active==0;
   if(isRoot)deadline=min(deadline,visits+perRoot);
   long long was=visits;
   bool ok=WaitGraph::phase(c,w,q,d);
   deadline=old;
   if(isRoot)cout<<"try "<<f<<" "<<t<<" "<<(ok?"PASS":"OPEN")<<" nodes "<<visits-was<<" total "<<visits<<endl;
   return ok;
 };
 struct Candidate{Home b;White w;int f,t;};
 vector<Candidate> a;
 auto add=[&](const Home&c,const White&w){
   if(!WaitGraph::safe(c,w,v))return false;
   int f=fst(b.o&~c.o),t=fst(c.o&~b.o);
   if(t>=64){U changed=0;for(int z=0;z<6;z++)changed|=b.pc[z]^c.pc[z];t=fst(changed&c.o);}
   if(allowed(f,t))a.push_back({c,w,f,t});return false;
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
 // Try core captures first, including a return by a currently
 // exterior defender.
 for(auto &c:a)if(c.w.n<z.n){
   if(attempt(c.b,c.w,v,c.f,c.t)){rootFrom=c.f;rootTo=c.t;return true;}
   if(stopped)return false;
 }
 for(int i=0;i<v.n;i++){
   Foe f=v.a[i];
   U from=b.from(f.t,z.o|v.occupied())&~b.pc[K];
   while(from){int j=pop(from);if(!allowed(j,f.t)||(b.at(j)==P&&f.t>=56))continue;
     Home c=b.go(j,f.t);White w=z;w.s-=unit(f);
     Outside after=v.remove(i);
     for(int k:{N,R,B,Q})after=after.forbid(k,f.t);
     // Instead of deleting the Black capturer, keep its lower position.
     if(limited([&](){return w.keep(plain(c),d); })||
        attempt(c,w,after,j,f.t)){
       rootFrom=j;rootTo=f.t;return true;
     }
     if(stopped)return false;
   }
 }
 for(auto &c:a){
   if(c.w.n<z.n)continue;
   if(stopped)return false;
   if(attempt(c.b,c.w,v,c.f,c.t)){rootFrom=c.f;rootTo=c.t;return true;}
 }
 return false;
}
} // namespace WaitGraph
