#include "phase16.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=4)return 2;
 init();int f=atoi(argv[1]),t=atoi(argv[2]);Watch::effort=atoll(argv[3]);
 State s=root(Q);s.b=s.b.go(11,3);
 bool seen=false;State v;
 all_events(s,[&](int a,int j,int c,int d,bool p,const State& u){
  if(!p&&a==1&&c==18&&d==Q){if(seen)abort();v=u;seen=true;}
 });
 if(!seen)return 2;s=v;
 if(!take_or_move(s,f,t))return 2;
 cout<<"earlyQxc6 "<<f<<" "<<t<<" "<<s.d<<" "<<s.w.quota<<endl;
 int n=0,gap=0;all_events(s,[&](int a,int j,int c,int d,bool p,const State& u){
  if(p)abort();auto before=Watch::cuts;bool ok=Watch::generic(u.b,u.w,u.d);
  cout<<"next "<<a<<" "<<j<<" "<<c<<" "<<d<<" "<<u.d<<" "<<u.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-before<<endl;
  ++n;gap+=!ok;
 });
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
