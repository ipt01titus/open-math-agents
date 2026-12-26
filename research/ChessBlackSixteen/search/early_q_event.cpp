#include "phase16.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 if(argc!=5)return 2;
 init();int op=atoi(argv[1]),t=atoi(argv[2]),k=atoi(argv[3]);Watch::effort=atoll(argv[4]);
 State s=root(Q);s.b=s.b.go(11,3);
 bool seen=false;State v;
 all_events(s,[&](int a,int j,int c,int d,bool p,const State& u){
  if(!p&&a==op&&c==t&&d==k){if(seen)abort();v=u;seen=true;}
 });
 if(!seen)return 2;
 bool ok=Watch::generic(v.b,v.w,v.d);
 cout<<"earlyQ "<<op<<" "<<t<<" "<<k<<" "<<v.d<<" "<<v.w.quota<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return !ok;
}
