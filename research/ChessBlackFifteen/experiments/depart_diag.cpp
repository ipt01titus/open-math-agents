#include "b7_phase.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc<7)return 2;
 init();int queen=atoi(argv[1]),from=atoi(argv[2]),to=atoi(argv[3]),d=atoi(argv[4]),h=atoi(argv[5]);Watch::effort=atoll(argv[6]);
 State s=event(Q,queen<32?4:3,queen,Q);
 s.d=d;s.w.quota=h;
 if(queen<0)s.w.s-=64; // a queen already captured (no observation)
 if(from>=0&&!take_or_move(s,from,to))return 2;
 if(from==-2){s.b=s.b.remove(1);}
 if(argc>=8){U mask=stoull(argv[7],nullptr,16);if(s.b.o&mask)return 2;core&=~mask;}
 if(argc>11&&!take_or_move(s,atoi(argv[10]),atoi(argv[11])))return 2;
 if(argc>=9&&atoi(argv[8])==1){
   bool ok=Watch::limited([&]{return s.w.hold(s.b,d);});
   cout<<"hold "<<queen<<" "<<from<<" "<<to<<" "<<hex<<core<<dec<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @ "<<clock()*1e-6<<endl;return !ok;
 }
 cout<<"phase "<<queen<<" "<<from<<" "<<to<<" "<<d<<" "<<h<<" "<<hex<<core<<dec<<endl;
 int n=0,gap=0;int filter=argc>9?atoi(argv[9]):-1;
 all_events(s,[&](int op,int j,int a,int k,bool prom,const State& v){
   if(filter>=0&&filter!=a)return;
   if(op==0)return;
   if(prom)abort();long before=Watch::cuts;
   bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"event "<<op<<" "<<a<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<(Watch::cuts-before)<<" @ "<<clock()*1e-6<<endl;
   ++n;gap+=!ok;
 },false);
 cout<<"total "<<n<<" "<<gap<<" @ "<<clock()*1e-6<<endl;return gap!=0;
}
