#include "phase19.hpp"
using namespace B7Event;
struct Event {int op,j,t,k;State v;};
vector<Event> todo(const State&s){vector<Event>a;all_events(s,[&](int op,int j,int t,int k,bool prom,const State&v){if(prom)abort();a.push_back({op,j,t,k,v});});return a;}
int main(int argc,char**argv){
 // Initial known a4 and b3 + b2 pawn, no man on b4. Enumerate source cases
 // for one changed White event. mode=0 blocking Qc8; 1 Qd8; 2 early Kd8.
 if(argc<9)return 2;init();int mode=atoi(argv[1]),ph=atoi(argv[2]),heavy=atoi(argv[3]),pin=atoi(argv[4]),dep=atoi(argv[5]);Watch::effort=atoll(argv[6]);int lo=atoi(argv[7]),hi=atoi(argv[8]);
 State s=mode==2?root(R,-1,ph):event(R,1,1,R);
 if(!take_or_move(s,mode==2?4:11,mode==0?2:3))abort();
 Watch::Outside known;known=known.add({49,P}).add({41,heavy}).add({32,pin});
 for(int k:{N,R,B,Q})known=known.forbid(k,33);
 if(!Watch::valid(s.w,known))abort();auto all=todo(s);set<int> filter;for(int a=9;a<argc;++a)filter.insert(atoi(argv[a]));int n=0,fail=0;
 for(int i=lo;i<hi&&i<(int)all.size();++i){auto e=all[i];if(e.op==0||(!filter.empty()&&!filter.count(i)))continue;const State&v=e.v;
   vector<pair<int,Watch::Outside>> cases;
   if(e.op==1)cases.push_back({-2,known});
   else if(e.op==3){
     Foe f=s.w.a[e.j];U exits=f.reach(Watch::observed(s.b,s.w,known))&~core&~known.occupied();
     while(exits){int x=pop(exits);cases.push_back({x,known.add({x,e.k})});}
   }else{
     U occ=Watch::observed(s.b,s.w,known),out=~core&~known.occupied();
     U src=e.k==P?(s.b.o&bit(e.t)?pawn[0][e.t]:bit(e.t+8)):atk(e.k,e.t,occ);
     int un=s.w.s-known.stock(),u=s.w.s-v.w.s;
     if(Watch::count(un,u)&&(src&out&known.allowed(e.k,e.t)))cases.push_back({-1,known});
     for(int j=0;j<known.n;++j)if(Watch::observed_entry(known.a[j],e.t,e.k,occ,s.b))cases.push_back({known.a[j].t,known.remove(j)});
   }
   if(cases.empty()){cout<<"event "<<i<<" "<<e.op<<" "<<e.j<<" "<<e.t<<" "<<e.k<<" IMPOSSIBLE"<<endl;continue;}
   bool ok=true;
   for(auto &[source,q]:cases){
     if(!Watch::valid(v.w,q))abort();bool yes=Watch::reply(v.b,v.w,q,v.d,dep,false);cout<<"source "<<i<<" "<<e.op<<" "<<e.j<<" "<<e.t<<" "<<e.k<<" "<<source<<" "<<(yes?"PASS":"OPEN")<<" "<<(yes?Watch::rootFrom:-1)<<" "<<(yes?Watch::rootTo:-1)<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;ok&=yes;
   }
   cout<<"event "<<i<<" "<<e.op<<" "<<e.j<<" "<<e.t<<" "<<e.k<<" "<<(ok?"PASS":"OPEN")<<endl;++n;fail+=!ok;
 }
 cout<<"done "<<n<<" "<<fail<<" @"<<clock()*1e-6<<endl;return fail!=0;
}
