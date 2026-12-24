#include "coverage.hpp"
namespace Coverage {
// Every first entry at t has one of the enumerated geometries. An
// immediate fourth-entry cutoff only asks whether the king was mated.
bool arrival(const Home&b, int d, int t){
 if(!b.safe() || (b.pc[K]&bit(t)) || !(ext(t,b.o)&~core))return false;
 if(d>1)return accept(b,d,t);
 return inbound(b,{},t,[&](Foe x){return b.remove(t).lives(x);});
}
Home step(Home b,int i,int j) {
 assert(b.safe() && (b.o&bit(i)) && (core&bit(j)) && !(b.o&bit(j)));
 // One double-step. Attacker outside core implies no en passant capturer.
 if(i==15&&j==31){
  assert((b.pc[P]&bit(i))&&!(b.o&bit(23)));
 }else{
  assert(b.quiet(i)&bit(j));
 }
 auto q=b.go(i,j);assert(q.safe());return q;
}
}

int main(){
 init();
 core=0xffffffff;
 Home b(start);
 vector<pair<int,int>> path{{1,18},{11,19},{2,20},{3,11},{6,21},{0,2},{15,31},{7,23}};
 for(int stage=0;stage<=8;++stage) {
  assert(b.safe());
  cout<<"after "<<stage<<" Black moves"<<endl;
  for(int r=0;r<4;++r){
   cout<<8-r<<" ";
   for(int f=0;f<8;++f){
    int t=f+8*r;
    if((b.pc[K]&bit(t))||!(ext(t,b.o)&~core)){cout<<'-';continue;}
    int d=4;
    while(d>0&&!Coverage::arrival(b,d,t))--d;
    cout<<d;
   }
   cout<<endl;
  }
  if(stage>=6){
   assert(Coverage::ok(b,4));cout<<"safe through 4 landings"<<endl;
  }
  if(stage<8)b=Coverage::step(b,path[stage].first,path[stage].second);
  else{
   b=Coverage::step(b,23,7);assert(Coverage::ok(b,4));
   cout<<"shuttle h8-h6-h8 OK"<<endl;
  }
 }
}
