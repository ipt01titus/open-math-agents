#define CHAIN_BATCH_LIBRARY
#include "../../ChessBlackTwentyOne/search/chain_batch21.cpp"
// On the first unchanged-core White move after Nd8, the rook might
// no longer be on b3. Try certifying the entire c6 -> Qc8 -> Qxb8 chain
// by discarding one or several exterior observations.
int main(int argc,char**argv){
 if(argc!=4)return 2;init();Watch::effort=atoll(argv[1]);initialTier=atoi(argv[2]);phaseLimit=atoll(argv[3]);
 if(!prepare())return 3;
 long long phaseEffort=Watch::effort;Watch::effort=max(phaseEffort,20000000LL);
 bool end=Watch::limited([&](){return trade.w.keep(trade.b,trade.d);});Watch::effort=phaseEffort;
 cout<<"handoff "<<(end?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<endl;
 if(!end)return 3;
 int mask,r;
 while(cin>>mask>>r){
  Watch::Outside v;
  if(mask&1)v=v.add({49,P});
  if(mask&2)v=v.add({r,R});
  if(mask&4)v=v.add({32,B});
  cout<<"root "<<mask<<" "<<r<<endl;capped=false;phaseCalls=0;
  bool ok=root(v);
  cout<<"result "<<mask<<" "<<r<<" "<<(ok?"PASS":"OPEN")<<" calls "<<phaseCalls<<" cap "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 }
}
