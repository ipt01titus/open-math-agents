#define CHAIN_LIBRARY
#include "../../ChessBlackTwentyOne/search/chain21.cpp"
bool nonwait22(const State&s,const Watch::Outside&v,int tier){
 int total=0,sources=0,passed=0;bool ok=Watch::safe(s.b,s.w,v);
 if(!ok){cout<<"unsafe-phase"<<endl;return false;}
 all_events(s,[&](int a,int j,int u,int k,bool prom,const State&node){
   if(!ok||a==0)return;
   ++total;
   if(prom)abort();
   if(node.d>0&&Watch::generic(node.b,node.w,node.d)){++passed;return;}
   auto cs=cases_for(s,v,a,j,u,k,node);
   for(auto &c:cs){
     ++sources;
     if(!child(node.b,node.w,c.obs,node.d,s.d,tier)){
       cout<<"open-event "<<a<<" "<<j<<" "<<u<<" "<<k<<" "<<c.source<<endl;ok=false;break;
     }
   }
   passed+=ok;
 },false);
 cout<<"nonwait "<<total<<" passed "<<passed<<" sources "<<sources<<" cap "<<capped<<" cuts "<<Watch::cuts<<endl;
 return ok;
}
#ifndef PARTITION22_LIBRARY
int main(int argc,char**argv){
 if(argc!=4)return 2;init();Watch::effort=atoll(argv[1]);initialTier=atoi(argv[2]);phaseLimit=atoll(argv[3]);
 int mode,q;U deny;
 // mode 0=Nd8; 1=Qc8; 2=Qd8. Optional exact queen or forbidden
 // unobserved queen squares. Include the same three known stack men.
 while(cin>>mode>>q>>deny){
  State s=event(R,1,1,R);
  if(!take_or_move(s,mode==0?18:11,mode==1?2:3))return 3;
  Watch::Outside v=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B});
  v.deny[4]=deny;
  if(q>=0)v=v.add({q,Q});
  if(!Watch::valid(s.w,v))return 3;
  cout<<"root "<<mode<<" "<<q<<" "<<deny<<endl;
  capped=false;phaseCalls=0;
  bool ok=nonwait22(s,v,initialTier);
  cout<<"result "<<mode<<" "<<q<<" "<<deny<<" "<<(ok?"PASS":"OPEN")<<" calls "<<phaseCalls<<" @ "<<clock()*1e-6<<endl;
 }
}
#endif
