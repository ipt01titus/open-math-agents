#include "phase16.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();int p=atoi(argv[1]),m=atoi(argv[2]);Watch::effort=atoll(argv[3]);
 if(p<0||p>1||m<0||m>2)return 2;
 State s=root(R,-1,p);
 if(!take_or_move(s,4,3))abort();
 if(m==1){
   if(!take_or_move(s,p?2:0,1))abort();
 }
 if(m==2){
   bool seen=false;State u;
   all_events(s,[&](int a,int j,int t,int k,bool prom,const State& v){
     if(a==1&&j==0&&t==1&&k==R&&!prom){u=v;seen=true;}
   });
   if(!seen)abort();s=u;
   if(!take_or_move(s,p?2:0,1))abort();
 }
 cout<<"kingearly "<<p<<" "<<m<<" "<<s.d<<" "<<s.w.quota<<" "<<s.w.s<<endl;
 int n=0,gap=0;all_events(s,[&](int a,int j,int t,int k,bool prom,const State& v){
   if(prom)abort();long before=Watch::cuts;
   bool ok=Watch::generic(v.b,v.w,v.d);
   cout<<"next "<<a<<" "<<j<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-before<<endl;
   ++n;gap+=!ok;
 });
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
