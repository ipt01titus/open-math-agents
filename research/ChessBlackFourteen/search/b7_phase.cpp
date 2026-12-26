#include "b7_phase.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=12)return 2;
 init();int first=atoi(argv[1]),op=atoi(argv[2]),u=atoi(argv[3]),x=atoi(argv[4]),
 f=atoi(argv[5]),t=atoi(argv[6]),f2=atoi(argv[7]),t2=atoi(argv[8]), wait=atoi(argv[9]);
 Watch::effort=atoll(argv[10]);int filter=atoi(argv[11]);
 State s=event(first,op,u,x);
 if(!take_or_move(s,f,t))return 2;
 if(f2>=0&&!take_or_move(s,f2,t2))return 2;
 int n=0,gap=0;long cuts=0;
 cout<<"state "<<first<<" "<<op<<" "<<u<<" "<<x<<" "<<f<<" "<<t<<" "<<f2<<" "<<t2<<" "<<s.d<<" "<<s.w.quota<<" "<<s.w.s<<endl;
 all_events(s,[&](int op2,int j,int a,int k,bool prom,const State& v){
   if(filter>=0&&filter!=op2)return;
   if(prom)abort();
   long before=Watch::cuts;
   bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"next "<<op2<<" "<<j<<" "<<a<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<(Watch::cuts-before)<<endl;
   ++n;gap+=!ok;
 },wait);
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
