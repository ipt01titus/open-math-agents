#pragma once
#include "keep.hpp"

// Every White occupant of ranks 5 through 8 is tracked, including kings.
// The region is fixed throughout. Internal square 0 is a8.
namespace PawnRun {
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
// d counts remaining landings. No capture condition.
struct White {
 Foe a[6];             // all White occupants of core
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
 bool lives(const Home&b)const{
   if(safe(b))return true;
   if(captures(b,[&](const Home&v,const White&r){return r.safe(v);}))return true;
   return waits(b,o,[&](const Home&v){return safe(v);});
 }

 // Universal checks on a White arrival from outside core.
 // With core fixed, an entering pawn necessarily lands on rank 5.
 template<class F>bool inbound(const Home&b,int t,F test)const{
   U occ=b.o|o;
   auto ordinary=[&](int k){return test(add(Foe(t,k),true),t,false);};
   if((s&3)&&(jump[t]&~core)&&!ordinary(N))return false;
   bool r=rook(t,occ)&~core,l=bishop(t,occ)&~core;
   if((r||l)&&(s&64)&&!ordinary(Q))return false;
   if(l&&(s&(16<<color(t)))&&!ordinary(B))return false;
   if(r&&(s&12)&&!ordinary(R))return false;
   if((b.o&bit(t)?pawn[0][t]:bit(t+8))&~core){
      assert(t>=24);
      if(!ordinary(P))return false;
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
   assert(n<=2&&s>=0&&s<=supply&&d>=1&&d<=6);
   int u=s;
   for(int i=0;i<2;i++)u=u*193+(i<n?1+6*a[i].t+a[i].k:0);
   return 100000000+14*u+2*d+phase;
 }

 // d is the number of landings left out of six. After landing four
 // require another if a White pawn is on rank 6. After landing five
 // require another if a White pawn is on rank 7. A pawn cannot reach
 // rank 7 earlier in any accepted branch.
 bool done(int d)const{
   if(d>2)return false;
   for(int i=0;i<n;++i)if(a[i].k==P&&a[i].t/8<=d)return false;
   return true;
 }
 // A genuine Black move is required.
 bool answer(const Home&b,int d)const{
   if(captures(b,[&](const Home&v,const White&r){return r.hold(v,d);}))return true;
   if(waits(b,o,[&](const Home&v){return hold(v,d);}))return true;
   // One additional defense, ...b7-b5. A pawn on its home square
   // cannot have moved. Both intervening and destination squares are
   // empty. No White man is on rank five, so en passant is impossible.
   return core==half && !(o&0xff000000ULL) && (b.pc[P]&bit(9))
       && !((b.o|o)&(bit(17)|bit(25))) && hold(b.go(9,25),d);
 }

 // All enemy moves which change the local placement, including the
 // departure of a recorded invader. A departure consumes no budget.
 bool phase(const Home&b,int d)const{
   if(!safe(b))return false;
   auto work=[&](){
     auto land=[&](const White&v,int t,bool promotion){
       Home h=b.remove(t);
       if(d==1)return v.lives(h);
       // Reject any earlier promotion or seventh-rank pawn on or
       // before the fourth landing.
       if(promotion)return false;
       if(d>=3&&v.a[v.n-1].k==P&&t<16)return false;
       if(v.done(d-1))return v.lives(h);

       return v.answer(h,d-1);
     };
     for(int i=0;i<n;i++)if(!internal(b,i,land))return false;
     for(int i=0;i<n;i++){
       if(a[i].k==P)continue;
       if(!drop(i,true).answer(b,d))return false;
     }
     U targets=core&~b.pc[K]&~o,preferred=Known::priority(b);
     // A new occupant cannot unblock a line. Its exterior source was
     // already treated as empty for every potential line of attack.

     // An arrival from outside cannot create an advanced pawn.
     // If it is terminal, only geometrically checking targets matter.
     if(d==1||(d<=3&&done(d-1)))targets&=ext(fst(b.pc[K]),b.o|o);
     while(targets){
       int t=Known::hot(targets,preferred);
       if(!(ext(t,b.o|o)&~core))continue;
       if(!inbound(b,t,land))return false;
     }
     return true;
   };
   if(d==1||n>1)return work();
   return Known::remember(b,key(d,true),work);
 }

 // For unchanged enemy placement either take an invader or shuttle
 // reversibly between two phases. This handles arbitrarily many waits.
 bool hold(const Home&b,int d)const{
   if(!safe(b))return false;
   auto work=[&](){
     if(!phase(b,d))return false;
     if(captures(b,[&](const Home&v,const White&r){return r.hold(v,d);}))return true;
     return Coverage::shuttle(b,o,[&](const Home&v){return phase(v,d);});
   };
   if(n>2)return work();
   return Known::remember(b,key(d,false),work);
 }
};
} // namespace PawnRun
