#define PARTITION22_LIBRARY
#include "../../ChessBlackTwentyTwo/search/partition22.cpp"
// Rb3xb8 after the Qd8xb8 trade. Observe the actual remaining
// White queen (or its absence) at the Black decision. The forbidden
// b4 case is not used in the proposed direct-trade policy.
int main(int argc,char**argv){
 if(argc!=4)return 2;init();Watch::effort=atoll(argv[1]);int tier=atoi(argv[2]),dep=atoi(argv[3]);phaseLimit=5000;
 State s=event(R,1,1,R);
 if(!take_or_move(s,11,3)||!take_or_move(s,3,1))return 3;
 // Capture at b8 by the remaining rook from b3.
 bool found=false;State node;
 all_events(s,[&](int a,int j,int t,int k,bool prom,const State&v){
  if(a==2&&t==1&&k==R&&!prom){node=v;found=true;}
 },false);
 if(!found)return 3;
 Watch::Outside obs=Watch::Outside{}.add({49,P}).add({32,B});
 for(int k:{N,R,B,Q})obs=obs.forbid(k,41);
 obs=obs.forbid(Q,33);
 int q;
 while(cin>>q){
  auto v=obs;auto z=node.w;
  if(q>=0){if(q<32||q>=64||q==32||q==33||q==41||q==49)return 2;v=v.add({q,Q});}
  else {if(!(z.s&64))return 2;z.s-=64;}
  capped=false;phaseCalls=0;
  bool ok=Watch::reply(node.b,z,v,node.d,dep,true);
  if(!ok&&tier>=0)ok=pairReply(node.b,z,v,node.d,tier);
  cout<<"result "<<q<<" "<<(ok?"PASS":"OPEN")<<" calls "<<phaseCalls<<" cap "<<capped<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;
 }
}
