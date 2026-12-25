#include "verifyt.hpp"
// An immediate second landing on turn five goes to midinstant.cpp.
// Under the matching root and first recapture, the handoff is already
// proved by hit.cpp for e6 and f6, full White stock, 5 landings 2 captures.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
double timer(){return (double)clock()/CLOCKS_PER_SEC;}
int stage,t,i,endJ,k0;
vector<Board> observed[6][32][6];
long immediate;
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
     if(j==4){++immediate;return false;}
     ++counts[j-1][invader][x.b][x.u];
     if((x.b==20||x.b==21||x.b==31))observed[invader][x.b][x.u].push_back(q);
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
 stage=3;scan(start); stage=4;scan(start);
 bool ok=true;
 long seconds=0,waits=0;
 for(int k=0;k<6;k++)legal+=firsts[k];
 if(endJ!=5)return 2;
 Home h=b;
 for(int j=stage;j<endJ;j++){
   auto m=plan.at(j);
   if(h.at(m.a)!=m.t||!(h.quiet(m.a)&bit(m.b)))return 1;
   for(int k=0;k<6;k++)waits+=waitcount[j][k];
   for(int s=0;s<32;s++)for(int x=0;x<6;x++){
     long tot=0;
     for(int k=0;k<6;k++)tot+=counts[j][k][s][x];
     if(!tot)continue;
     seconds+=tot;
     if(Extend::block(h,5,2,s))continue;
     auto v=White{}.add(Foe(s,x),true);
     v.quota=2-!!(bit(s)&h.o);
     auto y=h.remove(s);
     cerr<<"Target "<<j<<" "<<s<<" "<<x<<" @"<<timer()<<endl;
     if(y.at(m.a)==m.t&&(y.quiet(m.a,v.o)&bit(m.b))&&v.keep(y.go(m.a,m.b),4))continue;
     if(v.answer(y,4,true))continue;
     bool good=true;
     for(int k=0;k<6;k++)if(counts[j][k][s][x]){
       auto u=v;
       u.s-=unit(Foe(t,k));
       if(u.answer(y,4,true))continue;
       auto& row=observed[k][s][x];
       if(row.empty()){good=false;continue;}
       if((long)row.size()!=counts[j][k][s][x])abort();
       long okcount=0;
       cerr<<"Extra "<<k<<" "<<s<<" "<<x<<" "<<row.size()<<" @"<<timer()<<endl;
       for(auto& q:row){
         if(!q.each<0>(0,[&](M z){
           if(s==20&&z.a!=3&&z.t!=K)return false;
           if(s==21&&z.b!=21)return false;
           if(s==31&&z.a!=14&&z.a!=21)return false;
           if(z.b>=32)return false;
           auto after=q.moved(0,z);
           if(after.checked(0)||after.ep>=0)return false;
           return Exact::trial(after,4,v.quota,0);
         })){
           good=false;
           cerr<<"Detail gap "<<k<<" "<<s<<" "<<x<<" "<<okcount<<" @"<<timer()<<endl;
           break;
         }
         ++okcount;
       }
     }
     if(good)continue;
     cerr<<"Missing "<<j<<" "<<s<<" "<<x<<" "<<tot;
     for(int k=0;k<6;k++)cerr<<" "<<counts[j][k][s][x];
     cerr<<" @"<<timer()<<endl;
     ok=false;
   }
   h=h.go(m.a,m.b);
 }
 if(core!=half||!(h==Arrive::setup(0).go(i,t)))return 1;
 cout<<"4+5, immediate turn five separate "<<immediate<<", exact search "<<Exact::steps<<", target "<<t<<" "<<i<<" "<<legal<<" "<<seconds<<" "<<waits<<" "<<(ok?"PASS":"GAP")<<endl;
 return !ok||!legal;
}
int main(int argc,char**argv){
 if(argc<5)return 2;
 stage=atoi(argv[1]);t=atoi(argv[2]);i=atoi(argv[3]);endJ=atoi(argv[4]);k0=argc>5?atoi(argv[5]):-1;
 if(stage!=4||t!=20||i!=13||endJ!=5||k0!=-1)return 2;
 return run();
}
