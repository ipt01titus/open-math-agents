#include "arrive.hpp"
// 4th or 5th turn x b7. Answer ...Rb8, then ...Nf6, ...Qd7
// (or ...Qd7 if already developed). Every intervening second landing
// or withdrawal is handled on its actual board.
using namespace Reserves;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
double timer(){return (double)clock()/CLOCKS_PER_SEC;}
int stage,k0;
long already[8][7][32][6];
long firsts[6],waitcount[8][7],counts[8][7][32][6],legal;
Board play(Board p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
void scan(const Board&p,int j=0,int invader=-1){
 p.each<0>(1,[&](M x){
   auto q=p.moved(1,x);
   if(q.checked(1))return false;
   if(j<stage){
     if(x.b>=32)scan(play(q,plan.at(j)),j+1);
   }else if(j==stage){
     if(x.b!=9||(k0>=0&&x.u!=k0))return false;
     ++firsts[x.u];
     if((x.u!=R&&x.u!=Q)||!(p.side[0]&bit(9)))abort();
     auto r=play(q,{0,1,R,R});
     scan(r,j+1,x.u);
   }else if(x.b<32){
     if(x.b==4)abort();
     ++counts[j-1][x.a==9?K:invader][x.b][x.u];
   }else{
     auto r=play(q,plan.at(j-1));
     int k=x.a==9?K:invader;
     ++waitcount[j-1][k];
     if(j<5)scan(r,j+1,k);
   }
   return false;
 });
}
int run(){
 init();
 Home b(start);
 for(int j=0;j<stage;j++)b=b.go(plan[j].a,plan[j].b);
 if(b.at(9)!=P||b.at(0)!=R||!(b.quiet(0,bit(9))&bit(1)))return 1;
 b=b.remove(9).go(0,1);
 if(stage==3){
   // midb 4 proves the same second-landing classes after ...Nf6.
   stage=4; scan(start); stage=3;
   memcpy(already,counts,sizeof(counts));
   memset(counts,0,sizeof(counts));
   memset(firsts,0,sizeof(firsts));
   memset(waitcount,0,sizeof(waitcount));
 }
 scan(start);
 bool ok=true;
 for(int k=K;k>=R;k--){
   if(!firsts[k]&&k!=K)continue;
   auto w=White{};
   if(k!=K)w=w.add(Foe(9,k),true);
   w.quota=2;
   Home h=b;
   long second=0,waits=0,gap=0;
   for(int j=stage;j<5;j++){
     for(int s=0;s<32;s++){
       for(int x=0;x<6;x++)if(counts[j][k][s][x]){
         second+=counts[j][k][s][x];
         if(already[j][k][s][x])continue;
         // midline.cpp with 5.Qxc6+ Qd7 or 5.h5 Rxb7 on the full board.
         if(stage==3&&j==3&&k==K&&s==18&&x==Q){if(counts[j][k][s][x]!=109)abort();continue;}
         if(stage==3&&j==3&&k==R&&s==31&&x==P){if(counts[j][k][s][x]!=1)abort();continue;}
         int a=!!(h.o&bit(s));
         if(k==K&&Extend::block(h,5,2,s))continue;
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
     if(h.at(m.a)!=m.t||!(h.quiet(m.a,w.o)&bit(m.b)))return 1;
     h=h.go(m.a,m.b);
   }
   cerr<<"end "<<k<<" @"<<timer()<<endl;
   // The occupied b7 case is exactly hit.cpp with the retained
   // White piece on b7. A withdrawal needs a new proof.
   if(!(h==Arrive::setup(0).remove(9).go(0,1)))abort();
   bool covered=k==K?w.hold(h,5):true;
   if(core!=0xffffffff)return 1;
   cout<<stage+1<<" "<<k<<" "<<firsts[k]<<" "<<second<<" "<<waits<<" "<<gap<<" "<<covered<<" "<<(gap||!covered?"GAP":"PASS")<<endl;
   legal+=firsts[k];
   if(gap||!covered)ok=false;
 }
 return !ok||!legal;
}
int main(int argc,char**argv){
 if(argc<2)return 2;
 stage=atoi(argv[1]);k0=argc>2?atoi(argv[2]):-1;
 return run();
}
