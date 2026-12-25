// Both builds check the same rule for three captures.
// MID_FAST uses a more restrictive search and a late-position handoff.
// The default build uses the earlier ledger only after one paid capture.
#ifdef MID_FAST
#include "arrive.hpp"
#else
#include "inventory.hpp"
#endif
// Under the matching root and first recapture, the handoff is already
// proved by hit.cpp for e6 and f6, full White stock, 5 landings 2 captures.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
double timer(){return (double)clock()/CLOCKS_PER_SEC;}
int stage,t,i,endJ,k0;
long firsts[6],waitcount[8][6],counts[8][6][32][6],legal;
Board play(Board p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
int index_king;
void scan(const Board&p,int j=0,int invader=-1){
 p.each<0>(1,[&](M x){
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(j<stage){
     if(x.b>=32)scan(play(q,plan.at(j)),j+1);
   }else if(j==stage){
     if(x.b!=t||(k0>=0&&x.u!=k0))return false;
     ++firsts[x.u];
     if(x.u==P||x.u==K||!(p.side[0]&bit(t)))abort();
     auto b=Home(p);auto r=play(q,{i,t,b.at(i),b.at(i)});
     if(endJ>stage)scan(r,j+1,x.u);
   }else if(x.b<32){
     if(x.b==index_king)abort();
     ++counts[j-1][invader][x.b][x.u];
   }else{
     auto r=play(q,plan.at(j-1));
     ++waitcount[j-1][invader];
     if(j<endJ)scan(r,j+1,invader);
   }
   return false;
 });
}
int run(){
 init();
 Home b(start);
 for(int j=0;j<stage;j++)b=b.go(plan[j].a,plan[j].b);
 if(b.at(t)<0||!(b.from(t)&bit(i)))return 1;
 b=b.go(i,t);index_king=fst(b.pc[K]);
 scan(start);
 bool ok=true;
 for(int k=0;k<6;k++)if(firsts[k]){
   auto w=White{}.add(Foe(t,k),true).drop(0);
   w.quota=2;
   Home h=b;
   long second=0,waits=0,gap=0;
   for(int j=stage;j<endJ;j++){
     for(int s=0;s<32;s++){
       for(int x=0;x<6;x++)if(counts[j][k][s][x]){
         second+=counts[j][k][s][x];
         int a=!!(h.o&bit(s));
         if(Extend::block(h,5,2,s))continue;
         auto v=w.add(Foe(s,x),true);
         v.quota-=a;
         cerr<<"Material "<<j<<" "<<k<<" "<<s<<" "<<x<<" @"<<timer()<<endl;
         if(!v.answer(h.remove(s),4,true)){
           cerr<<"Missing "<<j<<" "<<k<<" "<<s<<" "<<x<<" "<<counts[j][k][s][x]<<endl;
           gap+=counts[j][k][s][x];
         }
       }
     }
     waits+=waitcount[j][k];
     auto m=plan.at(j);
     if(h.at(m.a)!=m.t||!(h.quiet(m.a)&bit(m.b)))return 1;
     h=h.go(m.a,m.b);
   }
   cerr<<"end "<<k<<" @"<<timer()<<endl;
#ifdef MID_FAST
   bool covered=false;
   if((t==20&&i==13)||(t==21&&i==12)){
     if(endJ!=5||!(h==Arrive::setup(0).go(i,t)))return 1;
     covered=true;
   }else covered=w.hold(h,5);
#else
   bool covered=w.hold(h,5);
#endif
   if(core!=0xffffffff)return 1;
   cout<<stage+1<<" "<<t<<" "<<i<<" "<<endJ<<" "<<k<<" "<<firsts[k]<<" "<<second<<" "<<waits<<" "<<gap<<" "<<covered<<" "<<(gap||!covered?"GAP":"PASS")<<endl;
   legal+=firsts[k];
   if(gap||!covered)ok=false;
 }
 return !ok||!legal;
}
int main(int argc,char**argv){
 if(argc<5)return 2;
 stage=atoi(argv[1]);t=atoi(argv[2]);i=atoi(argv[3]);endJ=atoi(argv[4]);k0=argc>5?atoi(argv[5]):-1;
 return run();
}
