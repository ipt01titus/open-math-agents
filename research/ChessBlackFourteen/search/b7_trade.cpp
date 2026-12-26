#include "b7_phase.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=9)return 2;
 init();int first=atoi(argv[1]),mask=atoi(argv[2]),f=atoi(argv[3]),t=atoi(argv[4]),
 mode=atoi(argv[5]), d=atoi(argv[6]),q=atoi(argv[7]);Watch::effort=atoll(argv[8]);
 if(first!=Q&&first!=R||mask<0||mask>3)return 2;
 State s{setup(0).remove(0).remove(9),White{},d,{}};
 s.w.s-=unit(Foe(9,first));s.w.quota=q;
 if(mask&1)core&=~bit(9);
 if(mask&2)core&=~bit(0);
 if(f>=0&&!take_or_move(s,f,t))return 2;
 if(!s.w.safe(s.b))return 2;
 cout<<"trade "<<first<<" "<<mask<<" "<<f<<" "<<t<<" "<<d<<" "<<q<<endl;
 if(mode==0){
   bool ok=Watch::limited([&](){return s.w.keep(s.b,d);});
   cout<<"hold "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
   return !ok;
 }
 int n=0,gap=0;
 all_events(s,[&](int op,int j,int a,int k,bool prom,const State& v){
   if(prom)abort();long before=Watch::cuts;
   bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"next "<<op<<" "<<j<<" "<<a<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(Watch::cuts-before)<<endl;
   ++n;gap+=!ok;
 },mode==1);
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
