#include "phase16.hpp"
using namespace B7Event;
// Test an actual exterior stack: b2 pawn, b3 heavy, a4 pinning bishop/queen.
// First attacker is the rook on b7 (stage=0) or b8 (stage=1).
int main(int argc,char**argv){
 if(argc!=9)return 2;
 init();int p=atoi(argv[1]),stage=atoi(argv[2]),heavy=atoi(argv[3]),pin=atoi(argv[4]),depth=atoi(argv[5]);
 Watch::effort=atoll(argv[6]);int f=atoi(argv[7]),t=atoi(argv[8]);
 if(p<0||p>1||stage<0||stage>1||heavy<R||heavy>Q||pin!=B&&pin!=Q||pin==Q&&heavy==Q)return 2;
 State s=stage?event(R,1,1,R):root(R,-1,p);
 Watch::Outside v;v=v.add({49,P}).add({41,heavy}).add({32,pin});
 bool ok=false;
 if(f>=0){
  if(!take_or_move(s,f,t))abort();
  ok=Watch::phase(s.b,s.w,v,s.d,depth-1);
 }else{
  ok=Watch::reply(s.b,s.w,v,s.d,depth,false);
  if(ok){f=Watch::rootFrom;t=Watch::rootTo;}
 }
 cout<<"stacked "<<p<<" "<<stage<<" "<<heavy<<" "<<pin<<" "<<depth<<" "<<s.d<<" "<<s.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<f<<" "<<t<<" cuts "<<Watch::cuts<<" tests "<<Watch::tests<<" @"<<clock()*1e-6<<endl;
 return !ok;
}
