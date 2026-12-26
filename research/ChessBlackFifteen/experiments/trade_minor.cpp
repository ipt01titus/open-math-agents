#include "b7_phase.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc<6)return 2;
 init();int remove=atoi(argv[1]),m=atoi(argv[2]),t=atoi(argv[3]),mode=atoi(argv[4]);Watch::effort=atoll(argv[5]);
 State s=event(Q,4,9,Q);
 s.b=s.b.remove(remove);s.w.s-=64;
 if(m>=0&&!take_or_move(s,m,t))return 2;
 cout<<"trade "<<remove<<" "<<m<<" "<<t<<" "<<mode<<" "<<Watch::effort<<endl;
 if(mode==0){
   bool ok=Watch::limited([&]{return s.w.keep(s.b,s.d);});
   cout<<"hold "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;return !ok;
 }
 int n=0,gap=0;
 all_events(s,[&](int op,int j,int a,int k,bool prom,const State& v){
   if(prom)abort();long before=Watch::cuts;
   bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"event "<<op<<" "<<a<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts-before<<" @ "<<clock()*1e-6<<endl;
   ++n;gap+=!ok;
 },mode==1);
 cout<<"total "<<n<<" "<<gap<<endl;return gap!=0;
}
