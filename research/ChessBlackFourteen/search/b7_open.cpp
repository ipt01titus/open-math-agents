#include "b7_phase.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=7)return 2;
 init();int first=atoi(argv[1]),p=atoi(argv[2]),f=atoi(argv[3]),t=atoi(argv[4]),mode=atoi(argv[5]);Watch::effort=atoll(argv[6]);
 State s=root(first,-1,p);
 if(!take_or_move(s,f,t))return 2;
 cout<<"open "<<first<<" "<<p<<" "<<f<<" "<<t<<endl;
 if(mode==0){
   bool ok=Watch::limited([&](){return s.w.hold(s.b,s.d);});
   cout<<"hold "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
   return !ok;
 }
 int n=0,gap=0;all_events(s,[&](int op,int j,int a,int k,bool prom,const State& v){
   if(prom)abort();long before=Watch::cuts;
   bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"next "<<op<<" "<<j<<" "<<a<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(Watch::cuts-before)<<endl;
   ++n;gap+=!ok;
 },mode!=2);
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
