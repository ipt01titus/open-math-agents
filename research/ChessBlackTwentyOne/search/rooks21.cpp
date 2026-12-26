#define CHAIN_LIBRARY
#include "chain21.cpp"

// A finite cover of every wait from stage 0, with its queen arbitrary.
// Only the remaining white rook can change an observed square.
// Stage 1 takes the upper rook after the following wait. This trades
// one move for a generic, independently closed continuation.
int main(int argc,char**argv){
 if(argc!=3)return 2;init();Watch::effort=atoll(argv[1]);initialTier=atoi(argv[2]);phaseLimit=30000;
 if(!prepare())return 3;
 bool safe=Watch::limited([&](){return trade.w.keep(trade.b,trade.d);});
 cout<<"trade "<<(safe?"PASS":"OPEN")<<endl;if(!safe)return 1;
 int r;
 while(cin>>r){
   if(r<32||r>63||r==32||r==49)return 3;
   capped=false;phaseCalls=0;
   Watch::Outside v=Watch::Outside{}.add({49,P}).add({r,R}).add({32,B});
   cout<<"rook "<<r<<endl;
   bool ok=Watch::safe(second.b,second.w,v)&&events_only(second,v,initialTier);
   cout<<"result "<<r<<" "<<(ok?"PASS":"OPEN")<<" calls "<<phaseCalls<<" cap "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 }
}
