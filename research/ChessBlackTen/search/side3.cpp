#define LATE_OMITTED
#include "verifyt.hpp"
// A quiet first landing on the third move. Capture it immediately.
// Keep the full board until a second landing or the handoff. On d7,
// ...Bxd7 is followed by ...Be6, ...Nf6, ...Qd7 on waits.
// The board after all setup moves is either the late
// setup, or the board after a fifth-turn b6/g6 arrival and recapture.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{3,11,Q,Q}};
double timer(){return (double)clock()/CLOCKS_PER_SEC;}
constexpr int stage=2;
int endJ=4;
int t,i;
vector<Board> rows[5][6][32][6];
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
     if(x.b!=t)return false;
     ++firsts[x.u];
     if(x.u==P||x.u==K||(p.side[0]&bit(t)))abort();
     auto b=Home(p);auto r=play(q,{i,t,b.at(i),b.at(i)});
     if(endJ>stage)scan(r,j+1,x.u);
   }else if(x.b<32){
     if(x.b==index_king||x.u!=x.t)abort();
     rows[j-1][invader][x.b][x.u].push_back(q);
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
 if(b.at(t)>=0||!(b.from(t)&bit(i)))return 1;
 b=b.go(i,t);index_king=fst(b.pc[K]);
 scan(start);
 bool ok=true;
 for(int k=0;k<6;k++)if(firsts[k]){
   auto w=White{}.add(Foe(t,k),true).drop(0);
   w.quota=3;
   Home h=b;
   long second=0,waits=0,gap=0;
   for(int j=stage;j<endJ;j++){
     for(int s=0;s<32;s++){
       for(int x=0;x<6;x++)if(counts[j][k][s][x]){
         second+=counts[j][k][s][x];
         int a=!!(h.o&bit(s));
         
         auto v=w.add(Foe(s,x),true);
         v.quota-=a;
         cerr<<"Material "<<j<<" "<<k<<" "<<s<<" "<<x<<" @"<<timer()<<endl;
         auto m=plan.at(j);
         if(t==17&&j==3&&s==31&&(k==B||k==R||x==Q)){
           for(const auto& q:rows[j][k][s][x]){
             if(!Exact::trial(play(q,m),4,3,0))return 1;
           }
           continue;
         }
         if(s!=m.a&&(h.remove(s).quiet(m.a,bit(s))&bit(m.b))&&v.keep(h.remove(s).go(m.a,m.b),4))continue;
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
   if(t==21||t==20||t==11){
     if(!(h==Arrive::setup(0)))return 1;
   }else{
     Home a(start);
     for(const M& m:vector<M>{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}})a=a.go(m.a,m.b);
     if(!(h==a.go(i,t)))return 1;
   }
   if(core!=half)return 1;
   cout<<"3 "<<t<<" "<<i<<" "<<endJ<<" "<<k<<" "<<firsts[k]<<" "<<second<<" "<<waits<<" "<<gap<<" 1 "<<(gap?"GAP":"PASS")<<endl;
   legal+=firsts[k];
   if(gap)ok=false;
 }
 return !ok||!legal;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 t=atoi(argv[1]);
 if(t==11){
   i=2;
   endJ=5;
   plan.at(2)={11,20,B,B};
   plan.at(3)={6,21,N,N};
   plan.push_back({3,11,Q,Q});
 }else if(t==21)i=6;
 else if(t==20){i=2;plan.at(2)={6,21,N,N};}
 else if(t==17||t==22){i=t-7;plan.at(3)={6,21,N,N};}
 else return 2;
 return run();
}
