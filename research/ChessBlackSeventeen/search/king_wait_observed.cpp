#include "phase17.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc<7||argc%2!=1)return 2;init();int t=atoi(argv[1]),k=atoi(argv[2]),dep=atoi(argv[3]);Watch::effort=atoll(argv[4]);
 State s=event(R,1,1,R);
 if(!take_or_move(s,11,2)||!take_or_move(s,4,3))abort(); // Qc8, one exterior wait, Kd8
 State v;bool hit=false;
 all_events(s,[&](int a,int j,int target,int kind,bool prom,const State& x){if(a==2&&target==t&&kind==k&&!prom){v=x;hit=true;}});
 if(!hit)abort();
 Watch::Outside known;known=known.add({49,P});
 for(int j=5;j<argc;j+=2)known=known.add({atoi(argv[j]),atoi(argv[j+1])});
 if(!Watch::valid(v.w,known))abort();bool ok=Watch::reply(v.b,v.w,known,v.d,dep,false);
 cout<<"waitobserved "<<t<<" "<<k;for(int j=5;j<argc;++j)cout<<" "<<argv[j];cout<<" budget "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(ok?Watch::rootFrom:-1)<<" "<<(ok?Watch::rootTo:-1)<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;return !ok;
}
