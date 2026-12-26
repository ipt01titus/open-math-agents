#include "phase16.hpp"
using namespace B7Event;
int main(int argc,char**argv){
 init(); if(argc!=2)return 2;
 int q=atoi(argv[1]); if(q!=33&&q!=41)return 2;
 State s=event(R,2,18,Q);
 if(!take_or_move(s,1,9))abort();
 bool seen=false;
 all_events(s,[&](int a,int j,int c,int k,bool prom,const State& v){
   if(a==2&&c==9&&k==R&&!prom){s.d=v.d;seen=true;}
 });
 // Explicit third white capture on b7 (the only R left outside).
 if(!seen)abort();
 s.b=s.b.remove(9);s.w=s.w.add(Foe(9,R),true);--s.w.quota;
 if(!take_or_move(s,4,3))abort();
 s.w=s.w.drop(1,true);
 // Conditional on Bb? h3 and empty g4: the legal exterior trade Bxh3.
 if(s.b.at(20)!=B||(s.b.o|s.w.o)&bit(29))abort();
 s.b=s.b.remove(20);s.w.s-=unit(Foe(47,B));
 Watch::effort=40000000;
 bool ok=Watch::limited([&]{return s.w.keep(s.b,s.d);});
 cout<<"departure "<<q<<" trade 20 47 if g4 empty, budget "<<s.d<<" "<<s.w.quota<<" reserve "<<s.w.s<<" "<<(ok?"PASS":"OPEN")<<" cuts "<<Watch::cuts<<" @"<<clock()*1e-6<<endl;
 return !ok;
}
