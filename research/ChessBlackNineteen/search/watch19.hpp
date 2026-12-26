#pragma once
#ifndef TIGHT_WATCH
#define TIGHT_WATCH
#endif
#ifdef MANY_INTRUDERS
#include "reordered/arrive3w.hpp"
#else
#include "limited/arrive3w.hpp"
#endif

namespace Watch {
using namespace Arrive;

long long effort=20000000;  // cutoff PER call into the generic solver
// Exact occupants plus forbidden source squares for the UNOBSERVED
// pieces in each material-limited class. The negative information is
// dropped before an arbitrary uncharged movement.
int cls(int k,int t){return k==N?0:k==R?1:k==B?2+color(t):k==Q?4:-1;}
struct Outside {
 array<Foe,16> a;
 // -1: unbounded white exterior pawns, otherwise the exact number
 // of unobserved pawns outside the FULL upper half.
 int unknownPawns=-1;
 int n=0;
 array<U,5> deny{};
 Outside clear_deny()const{Outside v=*this;v.deny.fill(0);return v;}
 Outside forbid(int k,int t)const{Outside v=*this;int j=cls(k,t);if(j<0)abort();v.deny[j]|=bit(t);return v;}
 U allowed(int k,int t)const{int j=cls(k,t);return j<0?~U(0):~deny[j];}
 Outside add(Foe f)const{
   if(n>=16)abort();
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
 if(v.unknownPawns>=0&&core!=half)abort();
 U seen=0;
 for(int i=0;i<v.n;i++){
   Foe f=v.a[i];
   if(f.t<32||f.t>=64||f.k==K||(seen&f.where())||!count(s,unit(f)))return false;
   seen|=f.where();s-=unit(f);
 }
 return true;
}
struct Key {
 array<U,23>a{};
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
 // Exact per-kind exterior bitboards: no truncated packed key.
 for(int i=0;i<v.n;i++)k.a[12+v.a[i].k]|=v.a[i].where();
 k.a[17]=v.unknownPawns+1;
 copy(v.deny.begin(),v.deny.end(),k.a.begin()+18);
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
 if((king[k]|(v.unknownPawns!=0?pawn[0][k]:0))&out)return false;
 if((w.s&3)&&(jump[k]&out&v.allowed(N,k)))return false;
 if((w.s&12)&&(rook(k,occ)&out&v.allowed(R,k)))return false;
 if((w.s&64)&&(rook(k,occ)&out&v.allowed(Q,k)))return false;
 if((w.s&(16<<color(k)))&&(bishop(k,occ)&out&v.allowed(B,k)))return false;
 if((w.s&64)&&(bishop(k,occ)&out&v.allowed(Q,k)))return false;
#else
 if(!w.safe(b))return false;
#endif
 for(int i=0;i<v.n;i++)if(v.a[i].reach(observed(b,z,v))&b.pc[K])return false;
 return true;
}
// At the last landing, a defender may choose different evasions for
// different actual configurations. For each candidate build the set
// of remaining exterior attackers that could invalidate it. If even
// allowing arbitrary placement and ignoring mutual blocking they cannot
// invalidate every candidate simultaneously, all actual positions live.
bool cover(const Home&b,const White&z,const Outside&v){
 struct Candidate{U n,r,l;int c;};
 vector<Candidate> a;
 auto add=[&](const Home&c,const White&w){
   if(a.size()>=24)return;
   int k=fst(c.pc[K]);
   U occ=observed(c,w,v),out=~core&~v.occupied();
   if((king[k]|(v.unknownPawns!=0?pawn[0][k]:0))&out)return;
   for(int i=0;i<w.n;i++)if(w.a[i].reach(occ)&bit(k))return;
   for(int i=0;i<v.n;i++)if(v.a[i].reach(occ)&bit(k))return;
   a.push_back({jump[k]&out,rook(k,occ)&out,bishop(k,occ)&out,color(k)});
 };
 add(b,z);
 z.captures(b,[&](const Home&c,const White&w){add(c,w);return false;});
 waits(b,z.o,[&](const Home&c){add(c,z);return false;});
 if(a.empty())return false;
 int s=z.s-v.stock();
 int q[5]={s&3,(s>>2)&3,(s>>4)&1,(s>>5)&1,(s>>6)&1};
 vector<uint32_t> masks[5];uint32_t all=(1u<<a.size())-1,span=0;
 int sum=0;
 for(int k=0;k<5;k++)if(q[k]){
   int mx=0;
   for(int p=0;p<64;p++)if(!(core&bit(p))&&!(v.occupied()&bit(p))&&!(v.deny[k]&bit(p))){
     uint32_t m=0;
     for(int i=0;i<(int)a.size();i++){
       auto c=a[i];
       U src=k==0?c.n:k==1?c.r:k==4?(c.r|c.l):(k==c.c+2?c.l:0);
       if(src&bit(p))m|=1u<<i;
     }
     if(m&&find(masks[k].begin(),masks[k].end(),m)==masks[k].end())masks[k].push_back(m);
     span|=m;mx=max(mx,__builtin_popcount(m));
   }
   sum+=mx*q[k];
 }
 if(span!=all||sum<(int)a.size())return true;
 int nodes=0;
 auto bad=[&](auto&&self,uint32_t u)->bool{
   if(!u||++nodes>3000)return true;
   uint32_t bit=u&-u;
   for(int k=0;k<5;k++)if(q[k]){
     --q[k];
     for(auto m:masks[k])if((m&bit)&&self(self,u&~m)){++q[k];return true;}
     ++q[k];
   }
   return false;
 };
 return !bad(bad,all);
}
// A stronger terminal cover test. All candidate evasions stay in core,
// so their geometric pseudo-legality is independent of the exterior.
// A putative mate must invalidate every candidate. We allow all assignments
// of remaining sliders/knights, up to 8 pawns and one king; unlike the old
// cover we do not put two different pieces on a single square. Additional
// unknown pieces can only BLOCK slider attacks; ignoring them is safe.
// The exact cover solver below is itself a sufficient test, not a mate finder.
#ifdef INJECTIVE_COVER
long long exactCovers=0,exactWins=0,coverCuts=0;
bool injective_cover(const Home&b,const White&z,const Outside&v){
 ++exactCovers;
 struct C {U occ;int k;};
 vector<C> candidates;
 auto add=[&](const Home&c,const White&w){
   if(candidates.size()>=60)return;
   int k=fst(c.pc[K]);U occ=observed(c,w,v);
   // Drop candidates already possibly attacked by known pieces; not
   // asserting that these attacks persist in the actual position.
   for(int i=0;i<w.n;i++)if(w.a[i].reach(occ)&bit(k))return;
   for(int i=0;i<v.n;i++)if(v.a[i].reach(occ)&bit(k))return;
   candidates.push_back({occ,k});
 };
 add(b,z);
 z.captures(b,[&](const Home&c,const White&w){add(c,w);return false;});
 waits(b,z.o,[&](const Home&c){add(c,z);return false;});
 if(candidates.empty())return false;
 // The pre-terminal representation has original material bounds.
 // A promoted piece on this last landing is recorded in z; unknown
 // pawn counts may be overestimated but cannot be underestimated.
 int s=z.s-v.stock();
 int q[7]={s&3,(s>>2)&3,(s>>4)&1,(s>>5)&1,(s>>6)&1,8,1};
 for(int i=0;i<z.n;i++){if(z.a[i].k==P)--q[5];if(z.a[i].k==K)--q[6];}
 for(int i=0;i<v.n;i++)if(v.a[i].k==P)--q[5];
 if(v.unknownPawns>=0)q[5]=min(q[5],v.unknownPawns);
 if(q[5]<0||q[6]<0)return false; // unreachable overapproximation, no proof used
 struct A{int cls,sq;U cover;};
 vector<A> as;
 vector<vector<int>> opts(candidates.size());
 U all=(U(1)<<candidates.size())-1,span=0;
 U empty=~core&~v.occupied();
 for(int k=0;k<7;k++)if(q[k]){
   U allowed=empty;
   if(k<5)allowed&=~v.deny[k];
   while(allowed){
     int p=pop(allowed);
     if((k==2||k==3)&&color(p)!=k-2)continue;
     // Omit impossible white pawns on rank one. King is not observed.
     if(k==5&&p>=56)continue;
     U mask=0;
     for(int i=0;i<int(candidates.size());i++){
       auto c=candidates[i];U src=0;
       switch(k){
         case 0:src=jump[c.k];break;
         case 1:src=rook(c.k,c.occ);break;
         case 2:case 3:src=bishop(c.k,c.occ);break;
         case 4:src=rook(c.k,c.occ)|bishop(c.k,c.occ);break;
         case 5:src=pawn[0][c.k];break;
         case 6:src=king[c.k];break;
       }
       if(src&bit(p))mask|=bit(i);
     }
     if(!mask)continue;
     int j=as.size();as.push_back({k,p,mask});span|=mask;
     U m=mask;while(m)opts[pop(m)].push_back(j);
   }
 }
 if(span!=all){++exactWins;return true;}
 int nodes=0;bool cut=false;
 // Search an injective covering placement; use the least-supported
 // remaining candidate. If the search is cut off, return POSSIBLE cover.
 // This deliberately ignores mutual ray blocking, making it weaker
 // than requiring actual simultaneous attacks, hence conservative.
 auto bad=[&](auto&&self,U uncovered,U used)->bool{
   if(!uncovered)return true;
   if(++nodes>20000){cut=true;return true;}
   int best=-1,nBest=INT_MAX;
   U u=uncovered;
   while(u){
     int i=pop(u),n=0;
     for(int j:opts[i]){auto a=as[j];if(q[a.cls]>0&&!(used&bit(a.sq)))++n;}
     if(!n)return false;
     if(n<nBest){best=i;nBest=n;if(n==1)break;}
   }
   for(int i:opts[best]){
     auto a=as[i];if(!q[a.cls]||(used&bit(a.sq)))continue;
     --q[a.cls];
     bool b=self(self,uncovered&~a.cover,used|bit(a.sq));
     ++q[a.cls];
     if(b)return true;
   }
   return false;
 };
 bool ok=!bad(bad,all,0);
 if(cut)++coverCuts;
 if(ok)++exactWins;
 return ok;
}
#endif

bool lives(const Home&b,const White&z,const Outside&v){
 if(z.lives(b)||safe(b,z,v))return true;
 if(z.captures(b,[&](const Home&c,const White&w){return safe(c,w,v);}))return true;
 if(waits(b,z.o,[&](const Home&c){return safe(c,z,v);}))return true;
 for(int i=0;i<v.n;i++){
   Foe f=v.a[i];
   U from=b.from(f.t,z.o|v.occupied())&~b.pc[K];
   while(from){Home c=b.remove(pop(from));White w=z;w.s-=unit(f);
     if(safe(c,w,v.remove(i)))return true;
   }
 }
 if(cover(b,z,v))return true;
#ifdef INJECTIVE_COVER
 return injective_cover(b,z,v);
#else
 return false;
#endif
}
// A known lower pawn has ordinary forward moves, including a
// double step from rank two, and diagonal captures only into the
// black core. The known set is never assumed to include a king, so
// a lower castling can change at most one observed rook.
U lower_waits(Foe f,U occ){
 if(f.k!=P)return f.reach(occ)&~core&~occ;
 U u=0;
 if(f.t>=8&&!(occ&bit(f.t-8))){
   u|=bit(f.t-8);
   if(f.t>=48&&f.t<56&&!(occ&bit(f.t-16)))u|=bit(f.t-16);
 }
 return u&~core;
}
bool observed_entry(Foe f,int t,int kind,U occ,const Home&b){
 if(f.k!=kind||unit(f)!=unit(Foe(t,kind)))return false;
 if(f.k==P){
   return b.o&bit(t)?bool(pawn[1][f.t]&bit(t)):f.t-8==t;
 }
 return f.reach(occ)&bit(t);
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
   if(!reply(b,z,v.clear_deny(),d,left,false))return false;
   for(int i=0;i<v.n;i++){
     U opts=lower_waits(v.a[i],observed(b,z,v));
     while(opts)if(!reply(b,z,v.move(i,pop(opts)).clear_deny(),d,left,false))return false;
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
   if(z.a[i].k==P&&(core==half||!(bit(z.a[i].t-8)&~core)))continue;
   White w=z.drop(i,true);
   if(generic(b,w,d))continue;
   if(left<=0)return false;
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
     }else if(unobserved&&!land(w,s,false,v))return false;
     // Or ANY one of the known outer pieces of the correct class.
     for(int i=0;i<v.n;i++){
       Foe f=v.a[i];
       if(observed_entry(f,s,w.a[w.n-1].k,observed(b,z,v),b))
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
 if(left<=0||z.n<0||d<1||z.n+d>6)return false;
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
