#include "phase17.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=6)return 2;init();int ns=atoi(argv[1]),qs=atoi(argv[2]),dep=atoi(argv[3]);Watch::effort=atoll(argv[4]);int extra=atoi(argv[5]);
 State s=event(R,1,1,R);
 if(!take_or_move(s,11,2)||!take_or_move(s,4,3))abort(); // Qc8, exterior wait, Kd8
 State v;bool hit=false;
 all_events(s,[&](int a,int j,int t,int k,bool prom,const State& x){if(a==1&&j==0&&t==2&&k==R&&!prom){v=x;hit=true;}});
 if(!hit)abort();
 Watch::Outside known;known=known.add({ns,N}).add({qs,Q});known=known.add({49,P});if(extra&1)known=known.add({32,B});if(extra&2)known=known.add({41,R});if(!Watch::valid(v.w,known))abort();bool ok=Watch::reply(v.b,v.w,known,v.d,dep,false);
 cout<<"double "<<ns<<" "<<qs<<" "<<extra<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?Watch::rootFrom:-1)<<" "<<(ok?Watch::rootTo:-1)<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;return !ok;
}
