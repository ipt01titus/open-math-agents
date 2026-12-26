#include "phase19.hpp"
using namespace B7Event;
// Split the unobserved, material-bounded class at a black-to-move
// node. Allow no such piece, or at least one at EVERY possible square.
// Other pieces remain arbitrary. Stock is an UPPER bound, not an
// assumption that missing original men still exist.
int units[5]={1,4,16,32,64};
int kinds[5]={N,R,B,B,Q};
void for_cases(const White &w,const Watch::Outside &v,int cls,
               auto f) {
 int u=units[cls],k=kinds[cls],num=Watch::count(w.s-v.stock(),u);
 if (!num) {f(w,v,-2);return;}
 White z=w;z.s-=num*u;f(z,v,-1);
 U places=~core&~v.occupied()&~v.deny[cls];
 while(places){int sq=pop(places);if((cls==2||cls==3)&&color(sq)!=cls-2)continue;
   f(w,v.add({sq,k}),sq);
 }
}
int main(int argc,char**argv){
 // queen-square, destination, kind, exact arrival source, class,
 // generic probe effort, watch depth, optional piece square filter.
 if(argc!=8&&argc!=9)return 2;init();
 int q=atoi(argv[1]),t=atoi(argv[2]),k=atoi(argv[3]),src=atoi(argv[4]),cls=atoi(argv[5]);Watch::effort=atoll(argv[6]);int depth=atoi(argv[7]),filter=argc==9?atoi(argv[8]):-999;
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside v=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});
 for(int c:{N,R,B,Q})v=v.forbid(c,33);
 bool seen=false;State node;
 all_events(s,[&](int a,int j,int u,int x,bool promo,const State&w){
   if(!promo&&a==2&&u==t&&x==k){seen=true;node=w;}
 });
 if(!seen)return 2;
 U occ=Watch::observed(s.b,s.w,v);
 bool legalSource=false;
 for(int i=0;i<v.n;i++)if(v.a[i].t==src){
   if(!Watch::observed_entry(v.a[i],t,k,occ,s.b))return 3;
   v=v.remove(i);legalSource=true;break;
 }
 if(!legalSource){
   if(!(atk(k,t,occ)&~core&~v.occupied()&v.allowed(k,t)&bit(src)))return 3;
   if(!Watch::count(s.w.s-v.stock(),unit({t,k})))return 3;
 }
 for(int z:{N,R,B,Q})v=v.forbid(z,src);
 int cases=0,passed=0;
 for_cases(node.w,v,cls,[&](const White&w,const Watch::Outside&r,int sq){
  if(filter!=-999&&sq!=filter)return;
  ++cases;
  auto prev=Watch::cuts;
  bool yes=Watch::reply(node.b,w,r,node.d,depth,true);
  // A positive may have exhausted exploratory failed alternatives:
  // every successful proof path itself uses only complete subproofs.
  if(yes)++passed;
  cout<<"split "<<q<<" "<<t<<" "<<k<<" "<<src<<" "<<cls<<" "<<sq<<" "<<(yes?"PASS":"OPEN")<<" "<<(yes?Watch::rootFrom:-1)<<" "<<(yes?Watch::rootTo:-1)<<" cuts "<<Watch::cuts-prev<<" tests "<<Watch::tests<<" @"<<clock()*1e-6<<endl;
 });
 cout<<"total "<<cases<<" pass "<<passed<<" @"<<clock()*1e-6<<endl;
 return passed!=cases;
}
