#pragma once
#include "xfast.hpp"

// No promotion before this handoff. At most five further
// White landings. Internal square 0 is a8. All Black pieces are in core.
// Core only shrinks. Every missing square is treated as exterior.
namespace Reserves {
constexpr U half=0xffffffff;
int color(int t){return ((t>>3)^t)&1;}
// Two knights, two rooks, one bishop of each color, one queen.
// Pawns and kings are deliberately unlimited.
constexpr int supply=2+2*4+16+32+64;
int unit(Foe f){
 switch(f.k){
   case P:case K:return 0;
   case N:return 1;
   case R:return 4;
   case B:return 16<<color(f.t);
   case Q:return 64;
   default:abort();
 }
}
struct ManyKey {
 array<U,11> a{};
 bool operator==(const ManyKey&x) const {return a==x.a;}
};
struct ManyHash {
 size_t operator()(const ManyKey&k)const{
   U h=0x9e3779b97f4a7c15ull;
   for(U x:k.a)h=(h^x)*0xbf58476d1ce4e5b9ull;
   return h^(h>>32);
 }
};
unordered_map<ManyKey,bool,ManyHash> manyCache;
bool may_hold(int n,int d){
#ifdef ALL_N
 return d==1||n+d<=6;
#else
 return d==1||(n<=4&&d<=2)||(n<=2&&d<=3)||n<=1;
#endif
}
// d counts remaining landings. Charge every capture, including at the last landing.
struct White {
 Foe a[6];             // all White occupants of core
 int quota=4;
 int n=0,s=supply;     // n recorded, s material available outside core
 U o=0;                // recorded occupancy

 White drop(int i,bool exterior=false)const{
   White z=*this;
   z.a[i]=a[--z.n];
   z.o^=a[i].where();
   if(exterior)z.s+=unit(a[i]);
   return z;
 }
 White add(Foe x,bool exterior)const{
   assert(n<6 && x.t>=0 && x.t<32 && !(o&x.where()));
   White z=*this;
   z.a[z.n++]=x;
   z.o|=x.where();
   if(exterior)z.s-=unit(x);
   return z;
 }

 // The first exterior square on any unblocked ray could contain a
 // matching slider. The adjacency test includes all possible pawn checks.
 bool safe(const Home&b)const{
   int k=fst(b.pc[K]);U occ=b.o|o;
   for(int i=0;i<n;++i)if(a[i].reach(occ)&bit(k))return false;
   if(king[k]&~core)return false;
   if((ext(k,occ)&~core&255)!=0)return false;
   if((s&3)&&(jump[k]&~core))return false;
   if((s&(12|64))&&(rook(k,occ)&~core))return false;
   if((s&(64|(16<<color(k))))&&(bishop(k,occ)&~core))return false;
   return true;
 }

 // Existence of a Black capture passing the supplied postcondition.
 template<class F>bool captures(const Home&b,F f)const{
   for(int i=0;i<n;i++)if(a[i].k!=K){
     U u=b.from(a[i].t,o);
     while(u)if(f(b.go(pop(u),a[i].t),drop(i)))return true;
   }
   return false;
 }
 // Theorem BlackBishop.dual_exit. Only d7 and f7 are tested.
 // No outside queen. Each file has a blocker below the king.
 // At most one outside light-squared bishop can exist before
 // or on landing six since a previous promotion triggers a separate proof.
 bool bishopEscape(const Home&b)const{
   if(core!=half || (s&64))return false;
   int i=fst(b.pc[K]);
   for(int k:{11,13}){
    if(!(king[i]&bit(k))||(b.o&bit(k)))return false;
    int j=0;while(j<n&&a[j].t!=k)j++;
    if(j<n&&a[j].k==K)return false;
    auto z=j==n?*this:drop(j);
    Home c=b.go(i,k);
    U occ=c.o|z.o;
    if(!(occ&(bit(k+8)|bit(k+16))))return false;
    for(int r=0;r<z.n;r++)if(z.a[r].reach(occ)&bit(k))return false;
   }
   return true;
 }
 // Each candidate is either the unchecked current position or a
 // legal local move subject to outside attacks on its resulting king.
 // Discard candidates threatened by unrestricted exterior pawns/kings.
 // To exclude mate it suffices to show the remaining candidates cannot
 // all be attacked simultaneously by the bounded exterior material.
 bool coverEscape(const Home&b)const{
   struct Candidate { U n,r,l; int color; };
   vector<Candidate> a;
   auto add=[&](const Home&c,const White&z){
     if(a.size()>=24)return;
     int k=fst(c.pc[K]);
     U occ=c.o|z.o, out=~core;
     if((king[k]|pawn[0][k])&out)return;
     for(int i=0;i<z.n;++i)if(z.a[i].reach(occ)&bit(k))return;
     a.push_back({jump[k]&out,rook(k,occ)&out,bishop(k,occ)&out,Reserves::color(k)});
   };
   add(b,*this);
   captures(b,[&](const Home&c,const White&z){add(c,z);return false;});
   waits(b,o,[&](const Home&c){add(c,*this);return false;});
   if(a.empty())return false;
   int quantity[5]={s&3,(s>>2)&3,(s>>4)&1,(s>>5)&1,(s>>6)&1};
   vector<uint32_t> masks[5];
   uint32_t all=(1u<<a.size())-1,unionMask=0;
   int maxsum=0;
   for(int type=0;type<5;++type){
     if(!quantity[type])continue;
     int mx=0;
     for(int p=0;p<64;++p)if(!(core&bit(p))){
       uint32_t u=0;
       for(int i=0;i<(int)a.size();i++){
         auto c=a[i];
         U src=type==0?c.n:type==1?c.r:type==4?(c.r|c.l):(c.color==type-2?c.l:0);
         if(src&bit(p))u|=1u<<i;
       }
       if(!u)continue;
       if(find(masks[type].begin(),masks[type].end(),u)==masks[type].end())masks[type].push_back(u);
       mx=max(mx,__builtin_popcount(u));
       unionMask|=u;
     }
     maxsum+=mx*quantity[type];
   }
   if(unionMask!=all||maxsum<(int)a.size())return true;
   // Overapproximate all choices, even permitting several men on the
   // same square. A cutoff returns "possibly covered", hence no proof.
   int nodes=0;
   auto canCover=[&](auto&&self,uint32_t u)->bool{
     if(!u||++nodes>2000)return true;
     uint32_t h=u&-u;
     for(int k=0;k<5;k++)if(quantity[k]){
       --quantity[k];
       for(uint32_t v:masks[k])if(v&h){
         if(self(self,u&~v)){++quantity[k];return true;}
       }
       ++quantity[k];
     }
     return false;
   };
   return !canCover(canCover,all);
 }
 bool lives(const Home&b)const{
   if(safe(b))return true;
   if(captures(b,[&](const Home&v,const White&r){return r.safe(v);}))return true;
   return waits(b,o,[&](const Home&v){return safe(v);})||bishopEscape(b)||coverEscape(b);
 }

 // Universal checks on a White arrival from outside core.
 // Promotions on landing five need a further full-material proof.
 template<class F>bool inbound(const Home&b,int t,F test)const{
   U occ=b.o|o;
   auto ordinary=[&](int k){return test(add(Foe(t,k),true),t,false);};
   if((s&3)&&(jump[t]&~core)&&!ordinary(N))return false;
   bool r=rook(t,occ)&~core,l=bishop(t,occ)&~core;
   if((r||l)&&(s&64)&&!ordinary(Q))return false;
   if(l&&(s&(16<<color(t)))&&!ordinary(B))return false;
   if(r&&(s&12)&&!ordinary(R))return false;
   if((b.o&bit(t)?pawn[0][t]:bit(t+8))&~core){
      if(t>=8){if(!ordinary(P))return false;}
      else for(int k=N;k<=Q;k++)if(!test(add(Foe(t,k),false),t,true))return false;
   }
   if((king[t]&~core)&&!b.from(t,o)&&!ordinary(K))return false;
   return true;
 }

 // White moves within core. The source may have shielded the king.
 template<class F>bool internal(const Home&b,int i,F test)const{
   White z=drop(i);
   Foe w=a[i];U opts=w.reach(b.o|o)&core&~o;
   if(w.k==P)opts=(opts&b.o)|(bit(w.t-8)&~b.o&~o&core);
   while(opts){
     int t=pop(opts);
     if(w.k==K&&b.from(t,z.o))continue;
     if(w.k==P&&t<8){
       for(int k=N;k<=Q;k++)if(!test(z.add(Foe(t,k),false),t,true))return false;
     }else if(!test(z.add(Foe(t,w.k),false),t,false))return false;
   }
   return true;
 }

 // Exact equality of Home, core and this code is required on a hit.
 // Slot 0 denotes an absent piece. A real piece uses 1 through 192.
 int key(int d,bool phase)const{
   assert(quota>=0&&quota<=4&&n<=2&&s>=0&&s<=supply&&d>=1&&d<=6);
   int u=s;
   for(int i=0;i<2;i++)u=u*193+(i<n?1+6*a[i].t+a[i].k:0);
   return 100000000+70*u+14*min(quota,d)+2*d+phase;
 }

 // The large key is exact, with no truncation of the observed pieces.
 template<class F>bool many(const Home&b,int d,bool ph,F work)const{
   if(Known::allowance==0)return false;
   if(Known::allowance>0)--Known::allowance;
   ManyKey k;copy(b.pc,b.pc+6,k.a.begin());
   k.a[6]=core;k.a[7]=o;k.a[8]=s;k.a[9]=n+8*(d+8*(min(quota,d)+8*ph));
   for(int i=0;i<n;i++)k.a[10]|=U(1+6*a[i].t+a[i].k)<<(8*i);
   auto it=manyCache.find(k);if(it!=manyCache.end())return it->second;
   bool ok=work();
   if(!ok&&Known::allowance==0)return false;
   if(manyCache.size()>250000)manyCache.clear();
   manyCache.emplace(k,ok);return ok;
 }

 // Black may conservatively exclude one square and return its occupant
 // to the exterior budget. This proof step leaves the chess position unchanged.
 template<class F>bool forget(int i,F act)const{
   // An unobserved promotion cannot occur on a forgotten square.
   if(a[i].t<8)return false;
   U old=core;
   core&=~a[i].where();
   bool ok=act(drop(i,true));
   core=old;
   return ok;
 }
 bool keep(const Home&b,int d)const{
   if(!safe(b))return false;
   if(d>=2 && quota && !phase(b,1))return false;
   if(n && d>=2){
     // Try retaining the exact intruder before omitting its square.
     if(may_hold(n,d)&&hold(b,d))return true;
     for(int i=n-1;i>=0;--i)if(forget(i,[&](const White&z){
       return d<=3&&z.n==0&&Extend::hold(b,d,quota) || z.keep(b,d);
     }))return true;
   }
   if(n&&d>=2)return false;
   if(!may_hold(n,d))return false;
   return hold(b,d);
 }

 // Every successful branch finds a real black move.
 bool answer(const Home&b,int d,bool /*exact*/=false)const{
   if(n>0&&n<=2&&d<=3&&Extend::respond(b,a[0],n==1?Foe{}:a[1],d,quota))return true;
   if(captures(b,[&](const Home&v,const White&r){return r.keep(v,d);}))return true;
   if(n>=1&&d>=2){
     if(may_hold(n,d)&&waits(b,o,[&](const Home&v){return keep(v,d);}))return true;
     for(int i=n-1;i>=0;--i)if(forget(i,[&](const White&z){
       return waits(b,z.o,[&](const Home&v){return z.keep(v,d);});
     }))return true;
     if(!may_hold(n,d))return false;
   }
   if(waits(b,o,[&](const Home&v){return keep(v,d);}))return true;
   if(core==half && !(o&0xff000000ULL)){
     U p=b.pc[P]&0xff00;
     while(p){
       int i=pop(p);
       if(!((b.o|o)&(bit(i+8)|bit(i+16)))&&keep(b.go(i,i+16),d))return true;
     }
   }
   return false;
 }

 // All enemy moves which change the local placement, including the
 // departure of a recorded invader. A departure consumes no budget.
 bool phase(const Home&b,int d)const{
   if(!safe(b))return false;
   auto work=[&](){
     auto land=[&](const White&v,int t,bool promotion){
       Home h=b.remove(t);
       White r=v;
       if((b.o&bit(t))&&--r.quota<0)return true;
       if(d==1)return v.lives(h);
       if(promotion){
         // After a promotion never use the pre-promotion material ledger.
         // Make a genuine capture and hand off to a proof allowing all
         // enemy material outside the smaller core.
         return v.captures(h,[&](const Home&c,const White&k){
           U old=core;
           core&=~k.o;
           bool ok=Extend::hold(c,d-1,r.quota);
           core=old;
           return ok;
         });
       }
       return r.answer(h,d-1,n>=2);
     };
     for(int i=0;i<n;i++)if(!internal(b,i,land))return false;
     for(int i=0;i<n;i++){
       if(a[i].k==P&&!(bit(a[i].t-8)&~core))continue;
       if(!drop(i,true).answer(b,d,n>=2))return false;
     }
     U targets=core&~b.pc[K]&~o,preferred=Known::priority(b);
     // A new occupant cannot unblock a line. Its exterior source was
     // already treated as empty for every potential line of attack.
     if(d==1)targets&=ext(fst(b.pc[K]),b.o|o);
     while(targets){
       int t=(targets&bit(20))?Known::hot(targets,bit(20)):Known::hot(targets,preferred);
       if(!(ext(t,b.o|o)&~core))continue;
       if(!n && (s==supply||d<=3) && Extend::block(b,d,quota,t))continue;
       if(!inbound(b,t,land))return false;
     }
     return true;
   };
   if(n>2)return many(b,d,true,work);
   return Known::remember(b,key(d,true),work);
 }

 // For unchanged enemy placement either take an invader or shuttle
 // reversibly between two phases. This handles arbitrarily many waits.
 bool hold(const Home&b,int d)const{
   if(!safe(b))return false;
   auto work=[&](){
#ifdef LATE_OMITTED
     if(!n && d<5 && (s==supply||d<=3) && Extend::hold(b,d,quota))return true;
#else
     if(!n && Extend::hold(b,d,quota))return true;
#endif
     if(!phase(b,d))return false;
     if(captures(b,[&](const Home&v,const White&r){return r.keep(v,d);}))return true;
     if(Coverage::shuttle(b,o,[&](const Home&v){return phase(v,d);}))return true;
     // Same budget, but a pawn advances. No reverse move is needed if
     // the new position itself has a certified infinite wait policy.
     if(d<=3){
       U p=b.pc[P];
       while(p){
         int i=pop(p); U q=b.quiet(i,o);
         while(q)if(keep(b.go(i,pop(q)),d))return true;
       }
     }
     return false;
   };
   if(n>2)return many(b,d,false,work);
   return Known::remember(b,key(d,false),work);
 }
};
} // namespace Reserves
