#define PARTITION22_LIBRARY
#include "../../ChessBlackTwentyTwo/search/partition22.cpp"
// Probe the new common repair B(e6)-c8, without the original queen
// observation, and with fixed observations at the immediate Qb4 case.
int main(int argc,char**argv){
 if(argc!=4)return 2;init();Watch::effort=atoll(argv[1]);int tier=atoi(argv[2]),mode=atoi(argv[3]);phaseLimit=8000;
 State s=event(R,1,1,R);
 if(!take_or_move(s,11,3)||!take_or_move(s,20,2))return 3;
 Watch::Outside obs;
 obs=obs.add({49,P}).add({32,B});if(mode)obs=obs.add({41,R});if(mode==2)obs=obs.add({33,Q});
 bool generic=Watch::limited([&](){return s.w.keep(s.b,s.d);});
 cout<<"generic "<<(generic?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" mode "<<mode<<endl;
 if(generic)return 0;
 bool ok=Watch::safe(s.b,s.w,obs);
 int n=0,sources=0,passed=0;
 if(!ok){cout<<"unsafe-phase\n";return 1;}
 all_events(s,[&](int a,int j,int t,int k,bool prom,const State&v){
  if(!a)return;
  ++n;
  if(!prom&&v.d>0&&Watch::generic(v.b,v.w,v.d)){++passed;return;}
  bool yes=true;
  for(auto&c:cases_for(s,obs,a,j,t,k,v)){
   ++sources;
   if(prom||!child(v.b,v.w,c.obs,v.d,s.d,tier)){
    yes=false;cout<<"open "<<a<<" "<<j<<" "<<t<<" "<<k<<" source "<<c.source<<" d "<<v.d<<" q "<<v.w.quota<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;break;
   }
  }
  passed+=yes;
 },false);
 cout<<"nonwait "<<n<<" passed "<<passed<<" sources "<<sources<<" cap "<<capped<<" cuts "<<Watch::cuts<<endl;
 return n!=passed;
}
