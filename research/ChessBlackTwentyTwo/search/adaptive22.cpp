#define CHAIN_LIBRARY
#include "../../ChessBlackTwentyOne/search/chain21.cpp"

// A reply to Rxb8+ must depend on exterior observations. For Qc8
// or Qd8, the next unchanged-core White move allows the rook trade.
// The complete nonwait frontier is checked independently. The trade's
// continuation is certified without relying on any exterior observation.
State before_reply(){return event(R,1,1,R);}
bool queen_trade_state(int to,State&phase,State&end){
 phase=before_reply();
 if(!take_or_move(phase,11,to))return false;
 end=phase;
 return take_or_move(end,to,1);
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();Watch::effort=atoll(argv[1]);initialTier=atoi(argv[2]);phaseLimit=atoll(argv[3]);
 for(int t:{2,3}){
  State s,e;bool geo=queen_trade_state(t,s,e);
  bool ok=geo&&Watch::limited([&](){return e.w.keep(e.b,e.d);});
  cout<<"trade "<<t<<" "<<(ok?"PASS":"OPEN")<<" stock "<<e.w.s<<" d "<<e.d<<" q "<<e.w.quota<<" cuts "<<Watch::cuts<<endl;
 }
 int q,t,r,h,p;
 // observation queen (or -1), destination for d7 queen, remaining
 // lower rook or queen square, heavy type, pin type (normally R/B).
 while(cin>>q>>t>>r>>h>>p){
  State s,e;if(!queen_trade_state(t,s,e))return 3;
  Watch::Outside v=Watch::Outside{}.add({49,P}).add({r,h}).add({32,p});
  if(q>=0)v=v.add({q,Q});
  if(!Watch::valid(s.w,v))return 3;
  cout<<"root "<<q<<" "<<t<<" "<<r<<" "<<h<<" "<<p<<endl;
  capped=false;phaseCalls=0;
  bool safe=Watch::safe(s.b,s.w,v);
  bool end=Watch::limited([&](){return e.w.keep(e.b,e.d);});
  bool ok=end&&safe&&events_only(s,v,initialTier);
  cout<<"result "<<q<<" "<<t<<" "<<r<<" "<<h<<" "<<p<<" "<<(ok?"PASS":"OPEN")
      <<" safe "<<safe<<" trade "<<end<<" calls "<<phaseCalls<<" cap "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 }
}
