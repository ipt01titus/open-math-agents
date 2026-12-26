#include "phase19.hpp"
using namespace B7Event;
// Test an explicit early branch before the known counterexample.
// Arguments: conditional depth, effort. Input: stage, rook phase,
// known Q square (-1 if no extra observation), heavy, pin, from, to.
int main(int argc,char**argv){
 if(argc!=3)return 2;init();int dep=atoi(argv[1]);Watch::effort=atoll(argv[2]);
 int stage,p,q,heavy,pin,f,t;
 while(cin>>stage>>p>>q>>heavy>>pin>>f>>t){
  State s=stage==0?root(R,-1,p):event(R,1,1,R);
  Watch::Outside known=Watch::Outside{}.add({49,P}).add({41,heavy}).add({32,pin});
  if(q>=0)known=known.add({q,Q});
  for(int k:{N,R,B,Q})known=known.forbid(k,33);
  if(!Watch::valid(s.w,known))abort();
  auto k0=s.b.at(f);auto old=s;int j=0;while(j<s.w.n&&s.w.a[j].t!=t)++j;
  if(j<s.w.n){if(s.w.a[j].k==K||!(s.b.from(t,s.w.o)&bit(f)))abort();s.w=s.w.drop(j);}
  else if(!(s.b.quiet(f,s.w.o)&bit(t)))abort();
  s.b=s.b.go(f,t);
  auto t0=clock();Watch::mem.clear();auto cut=Watch::cuts;
  cout<<"try "<<stage<<" "<<p<<" "<<q<<" "<<heavy<<" "<<pin<<" "<<f<<" "<<t<<" "<<s.d<<" "<<s.w.quota<<endl;
  bool ok=Watch::phase(s.b,s.w,known,s.d,dep);
  cout<<"root "<<stage<<" "<<p<<" "<<q<<" "<<heavy<<" "<<pin<<" "<<f<<" "<<t<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts-cut<<" @"<<(clock()-t0)*1e-6<<endl;
 }
}
