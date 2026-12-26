#include "phase17.hpp"
using namespace B7Event;
// Test a new actual keeper position for a given recovered early material.
// case 0 f7 Q/B/R removed, bishop e6; case 1 f7 removed, bishop f7;
// case 2 c8/e6 black bishop removed; case 3 b7 pawn removed.
int main(int argc,char**argv){
 if(argc!=7)return 2;init();int v=atoi(argv[1]),k=atoi(argv[2]),r=atoi(argv[3]),d=atoi(argv[4]),q=atoi(argv[5]);Watch::effort=atoll(argv[6]);
 if(r<0||r>4||k<0||k>Q||v<0||v>3)return 2;
 Home b=setup(0);int target=v<=1?13:v==2?2:9;
 b=b.remove(v==2?20:target);
 if(v==1)b=b.go(20,13);
 if(r>=3){
  b=b.go(4,2).go(0,r==3?3:4);
 }else if(r)b=b.go(0,r);
 White w=White{}.add({target,k},true).drop(0);w.quota=q;
 if(!w.safe(b))abort();int n=0,gap=0;
 cout<<"shell "<<v<<" "<<k<<" "<<r<<" budget "<<d<<" "<<q<<endl;
 all_events(State{b,w,d,{}},[&](int a,int j,int t,int k,bool prom,const State& v){
  if(prom)abort();auto before=Watch::cuts;bool ok=Watch::generic(v.b,v.w,v.d);
  cout<<"next "<<a<<" "<<j<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-before<<endl;
  ++n;gap+=!ok;
 },false);
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
