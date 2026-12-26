#define PARTITION22_LIBRARY
#include "partition22.cpp"

int main(int argc,char**argv){
 if(argc!=4)return 2;init();Watch::effort=atoll(argv[1]);initialTier=atoi(argv[2]);phaseLimit=atoll(argv[3]);
 State s=event(R,1,1,R);
 if(!take_or_move(s,11,2)||!take_or_move(s,2,1))return 3;
 // The Qd8 version of the initial blocking move yields the same trade.
 State alternate=event(R,1,1,R);
 if(!take_or_move(alternate,11,3)||!take_or_move(alternate,3,1)||
 !(alternate.b==s.b)||alternate.d!=s.d||alternate.w.s!=s.w.s||alternate.w.o!=s.w.o||alternate.w.quota!=s.w.quota)return 3;
 State end=s;
 if(!take_or_move(end,1,2))return 3;
 long long phaseEffort=Watch::effort;Watch::effort=max(phaseEffort,20000000LL);
 bool ready=Watch::limited([&](){return end.w.keep(end.b,end.d);});Watch::effort=phaseEffort;
 cout<<"handoff "<<(ready?"PASS":"OPEN")<<" d "<<end.d<<" q "<<end.w.quota<<" stock "<<end.w.s<<" cuts "<<Watch::cuts<<endl;
 if(!ready)return 1;
 int r,q;
 while(cin>>r>>q){
  Watch::Outside v=Watch::Outside{}.add({49,P}).add({r,R}).add({32,B});
  if(q>=0)v=v.add({q,Q});
  if(!Watch::valid(s.w,v))return 3;
  cout<<"root "<<r<<" "<<q<<endl;capped=false;phaseCalls=0;
  bool ok=nonwait22(s,v,initialTier);
  cout<<"result "<<r<<" "<<q<<" "<<(ok?"PASS":"OPEN")<<" calls "<<phaseCalls<<" @ "<<clock()*1e-6<<endl;
 }
}
