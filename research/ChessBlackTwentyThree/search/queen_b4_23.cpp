#define PARTITION22_LIBRARY
#include "../../ChessBlackTwentyTwo/search/partition22.cpp"
// Qc4-b4 vacates c4. In the exact shell B e6 can capture Rb3
// through the empty d5,c4. Forget the exterior Black capturer after
// a verified trade. These probes are conditional on that geometry.
int main(int argc,char**argv){
 if(argc!=4)return 2;init();int mode=atoi(argv[1]);Watch::effort=atoll(argv[2]);initialTier=atoi(argv[3]);phaseLimit=6000;
 State s=event(R,1,1,R);if(!take_or_move(s,11,3))return 3;
 Watch::Outside obs=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({33,Q});
 if(mode==0){s.b=s.b.remove(20);s.w.s-=4;obs=Watch::Outside{}.add({49,P}).add({32,B}).add({33,Q});}
 else if(mode==1){if(!take_or_move(s,3,2))return 3;}
 else if(mode==2){if(!take_or_move(s,20,11))return 3;}
 else if(mode==3){if(!take_or_move(s,21,11))return 3;}
 else if(mode==4){s.b=s.b.go(20,41);s.b=s.b.remove(41);s.w.s-=4;obs=Watch::Outside{}.add({49,P}).add({32,B}).add({33,Q});}
 bool generic=Watch::limited([&](){return s.w.keep(s.b,s.d);});
 cout<<"mode "<<mode<<" generic "<<(generic?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" stock "<<s.w.s<<endl;
 if(generic)return 0;
 bool yes=Watch::phase(s.b,s.w,obs,s.d,2);
 cout<<"observed-watch "<<(yes?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<endl;
 if(!yes)yes=finishPhase(s.b,s.w,obs,s.d,initialTier);
 cout<<"result "<<mode<<" "<<(yes?"PASS":"OPEN")<<" calls "<<phaseCalls<<" cap "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 return !yes;
}
