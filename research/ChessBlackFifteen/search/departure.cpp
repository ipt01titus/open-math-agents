#include "b7_phase.hpp"
using namespace B7Event;

// Root = late Qxb7 or Rxb7, ...Rb8, retreat to ranks 1--4.
// Both versions have EXACTLY the same abstract state: no intruder,
// the full original White stock, all Black men except the b7 pawn.
// The exact retreat destination is not used by the strategy.
State after_retreat(int first,int rook){
 State a=event(first,4,9,first);
 if(a.w.n||a.w.o||a.w.s!=supply||a.w.quota!=3||a.d!=5||core!=half)abort();
 // Black can move down the file, since the b7 pawn is gone and
 // there is no White piece on ranks five through eight.
 if(!take_or_move(a,1,17))abort();
 if(rook==9&&!take_or_move(a,17,9))abort();
 if(rook!=9&&rook!=17)abort();
 State alt=a;
 int other=rook==9?17:9;
 if(!take_or_move(alt,rook,other)||!take_or_move(alt,other,rook))abort();
 if(!(a.b==alt.b)||!a.w.safe(a.b))abort();
 return a;
}
// At this frontier (one newly arrived White man, d=4), the body
// of White::answer has no d<=3 Extend::respond shortcut. This is
// the same order of capture, forgetting, quiet and double-pawn
// alternatives, but it prints the actual first black move.
// Every acceptance still calls the same recursive White::keep.
struct Witness { int from=-1,to=-1,forgot=-1; };
bool answer4(const State& s,Witness& out){
 const Home& b=s.b;const White& w=s.w;
 if(w.n!=1||s.d!=4)abort();
 auto show=[&](const Home& h,const White& v,int forgotten){
   if(!v.keep(h,s.d))return false;
   U f=b.o&~h.o,t=h.o&~b.o;
   if(__builtin_popcountll(f)!=1||__builtin_popcountll(t)!=1)abort();
   out={fst(f),fst(t),forgotten};return true;
 };
 if(w.captures(b,[&](const Home& h,const White& v){return show(h,v,-1);}))return true;
 if(w.forget(0,[&](const White& v){
   return waits(b,v.o,[&](const Home& h){return show(h,v,w.a[0].t);});
 }))return true;
 if(!may_hold(w.n,s.d))return false;
 if(waits(b,w.o,[&](const Home& h){return show(h,w,-1);}))return true;
 if(core==half&&!(w.o&0xff000000ULL)){
   U p=b.pc[P]&0xff00;
   while(p){
     int i=pop(p);
     if(!((b.o|w.o)&(bit(i+8)|bit(i+16)))&&show(b.go(i,i+16),w,-1))return true;
   }
 }
 return false;
}
int main(int argc,char**argv){
 if(argc<3||argc>4)return 2;
 init();
 int rook=atoi(argv[1]);Watch::effort=atoll(argv[2]);
 int filter=argc==4?atoi(argv[3]):-1;
 State a=after_retreat(Q,rook),r=after_retreat(R,rook);
 if(!(a.b==r.b)||a.w.n!=r.w.n||a.w.s!=r.w.s||a.w.quota!=r.w.quota||a.d!=r.d)abort();
 cout<<"departure "<<rook<<" "<<Watch::effort<<" "<<filter<<" budget "<<a.d<<" "<<a.w.quota<<" reserve "<<a.w.s<<endl;
 int n=0,gap=0;set<pair<int,int>> seen;
 all_events(a,[&](int op,int j,int t,int k,bool prom,const State& v){
   if(op!=2||j!=-1||prom)abort();
   if(filter>=0&&filter!=t)return;
   if(!seen.insert({t,k}).second||v.d!=4||v.w.quota!=3-!!(a.b.o&bit(t))||core!=half)abort();
   long before=Watch::cuts;
   Witness wit;
   bool ok=Watch::limited([&]{return answer4(v,wit);});
   if(core!=half)abort();
   cout<<"next "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" reply "<<wit.from<<" "<<wit.to<<" "<<wit.forgot<<" cuts "<<Watch::cuts-before<<" @ "<<clock()*1e-6<<endl;
   ++n;gap+=!ok;
 },false);
 cout<<"phase "<<n<<" "<<gap<<" @ "<<clock()*1e-6<<endl;
 return gap!=0;
}
