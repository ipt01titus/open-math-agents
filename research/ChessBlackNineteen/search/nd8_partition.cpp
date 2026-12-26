#include "phase19.hpp"
using namespace B7Event;
struct C{int source;Watch::Outside obs;};
Watch::Outside empty_at(Watch::Outside v,int k){for(int f:{N,B,R,Q})v=v.forbid(f,k);return v;}
// All possible events for the known stack, with the queen observed on g4 or h3.
// This includes exact exterior source splits, not only a piece type.
int main(int argc,char**argv){
 if(argc!=5&&argc!=6)return 2;init();int q=atoi(argv[1]),dep=atoi(argv[2]);Watch::effort=atoll(argv[3]);int includeWait=atoi(argv[4]);int srcFilter=argc==6?atoi(argv[5]):-999;
 State s=event(R,1,1,R);if(!take_or_move(s,18,3))abort();
 Watch::Outside known=Watch::Outside{}.add({49,P}).add({41,R}).add({32,B}).add({q,Q});known=empty_at(known,33);
 if(!Watch::valid(s.w,known)||!Watch::safe(s.b,s.w,known))abort();
 set<array<int,4>> filter;int op,j,t,k;while(cin>>op>>j>>t>>k)filter.insert({op,j,t,k});
 int total=0,bad=0;
 all_events(s,[&](int a,int j,int t,int k,bool prom,const State&v){
  if(prom||!filter.empty()&&!filter.count({a,j,t,k}))return;
  vector<C> cases;
  if(a==0){
   cases.push_back({-1,known.clear_deny()});
   for(int i=0;i<known.n;i++){
    U src=Watch::lower_waits(known.a[i],Watch::observed(s.b,s.w,known));
    while(src){int x=pop(src);cases.push_back({1000+100*known.a[i].t+x,known.move(i,x).clear_deny()});}
   }
  }else if(a==1)cases.push_back({-2,known});
  else if(a==3){
   Foe f=s.w.a[j];U u=f.reach(Watch::observed(s.b,s.w,known))&~core&~known.occupied();
   while(u){int x=pop(u);cases.push_back({x,known.add({x,k})});}
  }else{
   U occ=Watch::observed(s.b,s.w,known),out=~core&~known.occupied();
   U as=k==P?(s.b.o&bit(t)?pawn[0][t]:bit(t+8)):atk(k,t,occ);
   int stock=s.w.s-known.stock(),u=s.w.s-v.w.s;
   if(Watch::count(stock,u)){
    U src=as&out&known.allowed(k,t);
    while(src){int p=pop(src);if(k==P&&p>=56)continue;cases.push_back({p,empty_at(known,p)});}
   }
   for(int i=0;i<known.n;i++)if(Watch::observed_entry(known.a[i],t,k,occ,s.b))cases.push_back({known.a[i].t,empty_at(known.remove(i),known.a[i].t)});
  }
  bool ok=true;int gaps=0;
  for(auto &c:cases){if(srcFilter!=-999&&c.source!=srcFilter)continue;Watch::mem.clear();auto cc=Watch::cuts;bool yes=Watch::reply(v.b,v.w,c.obs,v.d,dep,false);
   cout<<"source "<<q<<" "<<a<<" "<<j<<" "<<t<<" "<<k<<" "<<c.source<<" "<<(yes?"PASS":"OPEN")<<" "<<(yes?Watch::rootFrom:-1)<<" "<<(yes?Watch::rootTo:-1)<<" cuts "<<Watch::cuts-cc<<" @"<<clock()*1e-6<<endl;ok&=yes;gaps+=!yes;
  }
  cout<<(srcFilter==-999?"event ":"filtered ")<<q<<" "<<a<<" "<<j<<" "<<t<<" "<<k<<" "<<cases.size()<<" "<<gaps<<" "<<(ok?"PASS":"OPEN")<<endl;++total;bad+=!ok;
 },includeWait);
 cout<<"done "<<total<<" "<<bad<<" @"<<clock()*1e-6<<endl;return bad!=0;
}
