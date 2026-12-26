#define main previous_main
#include "../../ChessBlackTwenty/search/adaptive_pair20.cpp"
#undef main

// Each invocation proves exactly one changed-observation move, or a full pair.
// Search bounds only cause OPEN. No cutoff or prior PASS string is used as a proof.
int main(int argc,char**argv){
 if(argc!=9)return 2;
 init();
 int q=atoi(argv[1]),src=atoi(argv[2]),dst=atoi(argv[3]),f=atoi(argv[4]),t=atoi(argv[5]);
 Watch::effort=atoll(argv[6]);initialTier=atoi(argv[7]);phaseLimit=atoll(argv[8]);
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside obs=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
 bool ok=false;
 cout<<"start "<<q<<" "<<src<<" "<<dst<<" "<<f<<" "<<t<<endl;
 if(src>=0){
   int i=0;while(i<obs.n&&obs.a[i].t!=src)i++;
   if(i==obs.n||!(Watch::lower_waits(obs.a[i],Watch::observed(s.b,s.w,obs))&bit(dst)))return 3;
   obs=obs.move(i,dst);
   if(f<0){
     ok=Watch::reply(s.b,s.w,obs,s.d,watchDepth,true);
     if(ok)cout<<"watch PASS"<<endl;
     else if(initialTier>=0)ok=pairReply(s.b,s.w,obs,s.d,initialTier);
   }else{
     if(!(s.b.quiet(f,s.w.o)&bit(t)))return 3;
     ok=finishPhase(s.b.go(f,t),s.w,obs,s.d,initialTier);
   }
 }else{
   if(f<0)ok=Watch::reply(s.b,s.w,obs,s.d,watchDepth,true);
   else {
     if(!(s.b.quiet(f,s.w.o)&bit(t)))return 3;
     Home b=s.b.go(f,t);
     if(src==-1)ok=partner(b,s.w,obs,s.d,initialTier);
     else{
       // Fixed return shuttle: the other phase is the original board.
       if(!(b.quiet(t,s.w.o)&bit(f))||!(b.go(t,f)==s.b))return 3;
       bool a=local(s.b,s.w,obs,s.d,initialTier);
       cout<<"original "<<(a?"PASS":"OPEN")<<endl;
       ok=a&&local(b,s.w,obs,s.d,initialTier);
     }
   }
 }
 cout<<"result "<<q<<" "<<src<<" "<<dst<<" "<<f<<" "<<t<<" "<<(ok?"PASS":"OPEN")
 <<" phasecalls "<<phaseCalls<<" paircalls "<<pairCalls<<" certified "<<certifiedPairs
 <<" capped "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 return !ok;
}
