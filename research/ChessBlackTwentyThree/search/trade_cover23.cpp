#define PARTITION22_LIBRARY
#include "../../ChessBlackTwentyTwo/search/partition22.cpp"
// Coverage of the exceptional trade-phase events. The computational
// abstraction is the corrected prior engine, not a Lean simulation.
int main(){
 init();Watch::effort=20000000;phaseLimit=5000;
 State s=event(R,1,1,R);
 if(!take_or_move(s,11,3)||!take_or_move(s,3,1))return 2;
 auto obs=Watch::Outside{}.add({49,P}).add({32,B}).add({41,R}).forbid(Q,33);
 if(!Watch::valid(s.w,obs)||!Watch::safe(s.b,s.w,obs))return 3;
 int n=0,nq=0,nr=0;
 all_events(s,[&](int a,int j,int t,int k,bool prom,const State&v){
  if(!a)return;
  ++n;
  if(a==2&&t==1&&(k==Q||k==R)){
   auto cs=cases_for(s,obs,a,j,t,k,v);
   cout<<"source-cover "<<k<<" count "<<cs.size();
   for(auto &c:cs)cout<<" "<<c.source;
   cout<<endl;
   if(k==Q)nq+=cs.size();
   else {nr+=cs.size();for(auto&c:cs)if(c.source!=41)abort();}
  }
 },false);
 State end=s;if(!take_or_move(end,1,3))return 4;
 bool ok=Watch::limited([&](){return end.w.keep(end.b,end.d);});
 cout<<"events "<<n<<" Q-sources "<<nq<<" R-sources "<<nr<<" handoff "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<endl;
 return n!=85||nq!=0||nr!=1||!ok||Watch::cuts;
}
