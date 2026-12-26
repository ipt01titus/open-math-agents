#include "phase16.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=2)return 2;
 init();Watch::effort=atoll(argv[1]);
 State s=root(Q);s.b=s.b.go(11,3);
 auto ev=[&](int op,int j,int t,int k){bool seen=false;State v;
  all_events(s,[&](int a,int b,int c,int d,bool p,const State& u){
   if(!p&&a==op&&b==j&&c==t&&d==k){if(seen)abort();v=u;seen=true;}
  });
  if(!seen)abort();s=v;
 };
 ev(1,0,18,Q);if(!take_or_move(s,3,11))abort();
 ev(1,0,11,Q);if(!take_or_move(s,20,11))abort();
 cout<<"earlyQxc6Qxd7 "<<s.d<<" "<<s.w.quota<<endl;
 int n=0,gap=0;all_events(s,[&](int a,int j,int c,int d,bool p,const State& u){
  if(p)abort();auto before=Watch::cuts;bool ok=Watch::generic(u.b,u.w,u.d);
  cout<<"next "<<a<<" "<<j<<" "<<c<<" "<<d<<" "<<u.d<<" "<<u.w.quota<<" "<<(ok?"PASS":"OPEN")<<" "<<Watch::cuts-before<<endl;
  ++n;gap+=!ok;
 });
 cout<<"phase "<<n<<" "<<gap<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return gap!=0;
}
