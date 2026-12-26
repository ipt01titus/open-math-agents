#define main previous_main
#include "../../ChessBlackTwenty/search/adaptive_pair20.cpp"
#undef main

// Three-step defensive chain after a root low move:
// c7c6, then Qd7c8, then Qc8xb8 on each successive uncharged wait.
// Last phase trades the intruder and has an entirely generic hold proof.
// Charged moves/departures are verified independently at the two
// preceding phases. No assumed unbounded wait certificate is used.
State first,second,trade;
bool prepare(){
 first=event(R,1,1,R);
 if(!take_or_move(first,18,3)||!take_or_move(first,10,18))return false;
 second=first;if(!take_or_move(second,11,2))return false;
 trade=second;if(!take_or_move(trade,2,1))return false;
 return true;
}
bool events_only(State s,const Watch::Outside&v,int tier){
 int total=0,bad=0;
 all_events(s,[&](int a,int j,int u,int k,bool prom,const State&node){
   if(a==0)return;
   ++total;
   if(prom)abort(); // no possible rank-8 pawn landing in these phases
   if(node.d>0&&Watch::generic(node.b,node.w,node.d))return;
   for(auto &c:cases_for(s,v,a,j,u,k,node))if(!child(node.b,node.w,c.obs,node.d,s.d,tier)){
     ++bad;cout<<"open-event "<<a<<" "<<j<<" "<<u<<" "<<k<<" "<<c.source<<endl;break;
   }
 },false);
 cout<<"nonwait "<<total<<" open "<<bad<<" cuts "<<Watch::cuts<<endl;
 return !bad;
}

#ifndef CHAIN_LIBRARY
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;init();int ph=atoi(argv[1]),q=atoi(argv[2]);Watch::effort=atoll(argv[3]);initialTier=atoi(argv[4]);phaseLimit=20000;
 if(!prepare())return 3;
 // q=-1 means the completely unobserved generic phase.
 State s=ph==0?first:ph==1?second:trade;
 if(ph==-1){s=event(R,1,1,R);if(!take_or_move(s,18,3))return 3;}
 cout<<"chain "<<ph<<" "<<q<<" budget "<<s.d<<" "<<s.w.quota<<endl;
 if(ph==2){
   bool ok=Watch::limited([&](){return trade.w.keep(trade.b,trade.d);});
   cout<<"result "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;return !ok;
 }
 if(q==-1){
   bool ok=Watch::limited([&](){return s.w.phase(s.b,s.d);});
   cout<<"result "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;return !ok;
 }
 int r=argc==6?atoi(argv[5]):41;
 Watch::Outside v=Watch::Outside{}.add({49,P}).add({r,R}).add({32,B});
 if(q>=0)v=v.add({q,Q});
 // Independent nonwait proofs at the selected phase; no waits included.
 bool ok=events_only(s,v,initialTier);
 cout<<"result "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;return !ok;
}
#endif
