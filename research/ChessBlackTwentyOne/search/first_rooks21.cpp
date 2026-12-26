#define CHAIN_BATCH_LIBRARY
#include "chain_batch21.cpp"

// Exact observed rook relocation on the FIRST wait after Nd8.
// Queen is not monitored. This tests the remainder of the
// three-observation stack beyond the q=g4/h3 specialization.
int main(int argc,char**argv){
 if(argc!=3)return 2;init();Watch::effort=atoll(argv[1]);initialTier=atoi(argv[2]);phaseLimit=10000;
 if(!prepare())return 3;
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))return 3;
 Watch::Outside v=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B});
 U opts=Watch::lower_waits(Foe(41,R),Watch::observed(s.b,s.w,v));
 bool tradeOK=Watch::limited([&](){return trade.w.keep(trade.b,trade.d);});
 if(!tradeOK)return 1;
 int t;
 while(cin>>t){
  if(!(opts&bit(t)))return 3;
  auto vv=v.move(1,t);capped=false;phaseCalls=0;
  cout<<"first-rook "<<t<<endl;
  bool ok=Watch::reply(s.b,s.w,vv,s.d,watchDepth,true);
  if(!ok)ok=root(vv);
  cout<<"result "<<t<<" "<<(ok?"PASS":"OPEN")<<" calls "<<phaseCalls<<" cap "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 }
}
