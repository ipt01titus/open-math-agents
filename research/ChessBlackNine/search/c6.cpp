#include "inventory.hpp"
// 1.e3 or e4 Nc6 2.Bb5 d6 3.Bxc6+ bxc6. Separate the next
// actual White landing and play ...Be6 on a wait.
vector<M> plan{{1,18,N,N},{11,19,P,P},{9,18,P,P},{2,20,B,B}};
long counts[32][6],first,waitsCount;
Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
  auto q=p.moved(1,m);
  if(q.checked(1))return false;
  if(j==0||(j==1&&m.b==25&&m.u==B)||(j==2&&m.b==18&&m.u==B)){
   if(j==2)++first;
   scan(play(q,plan.at(j)),j+1);
  }else if(j==3){
   if(m.b<32)++counts[m.b][m.u];
   else{play(q,plan.at(j));++waitsCount;}
  }
  return false;
 });
}
int main(){
 init();
 scan(start);
 Home b(start);
 for(int j=0;j<3;j++)b=b.go(plan[j].a,plan[j].b);
 auto w=Reserves::White{}.add(Foe(18,B),true).drop(0);
 w.quota=1;
 long fast=0;
 for(int t=0;t<32;t++){
   for(int x=0;x<6;x++)if(counts[t][x]){
     fast+=counts[t][x];
     if(Extend::block(b,4,1,t))continue;
     auto v=w.add(Foe(t,x),true);
     v.quota-=!!(bit(t)&b.o);
     if(!v.answer(b.remove(t),3))return 1;
   }
 }
 if(first!=2||!w.hold(b.go(2,20),4)||core!=0xffffffff)return 1;
 cout<<"2.Bb5 d6 3.Bxc6+ bxc6. Histories "<<first<<", third "<<fast<<", waits "<<waitsCount<<", PASS"<<endl;
 return 0;
}
