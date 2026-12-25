#include "inventory.hpp"
// 4.Rxf7 Bxf7. After an exterior move play ...Nf6,
// after another ...Be6. Handle intervening landings immediately.
namespace Rook {
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{20,13,B,B},{6,21,N,N},{13,20,B,B}};
long counts[6][32][6],first,waitsCount[6];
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
   if(j<3){
     if(m.b>=32)scan(play(q,plan.at(j)),j+1);
   }else if(j==3){
     if(m.b==13&&m.t==R){++first;scan(play(q,plan.at(j)),j+1);}
   }else if(m.b<32)++counts[j][m.b][m.u];
   else{
     auto r=play(q,plan.at(j));
     ++waitsCount[j];
     if(j==4)scan(r,5);
   }
   return false;
 });
}
int run(){
 init();
 scan(start);
 Home b(start);
 for(int j=0;j<4;j++)b=b.go(plan[j].a,plan[j].b);
 auto w=Reserves::White{}.add(Foe(13,R),true).drop(0);
 w.quota=1;
 long fast[6]={};
 for(int j:{4,5}){
   for(int t=0;t<32;t++){
     for(int x=0;x<6;x++)if(counts[j][t][x]){
       fast[j]+=counts[j][t][x];
       if(Extend::block(b,5,1,t))continue;
       auto v=w.add(Foe(t,x),true);
       v.quota-=!!(bit(t)&b.o);
       if(!v.answer(b.remove(t),4))return 1;
     }
   }
   b=b.go(plan[j].a,plan[j].b);
 }
 if(first!=2||!w.hold(b,5)||core!=0xffffffff)return 1;
 cout<<"4.Rxf7 Bxf7. First "<<first<<", immediate second "<<fast[4]<<", waits "<<waitsCount[4]<<", delayed second "<<fast[5]<<", double waits "<<waitsCount[5]<<", PASS"<<endl;
 return 0;
}
}
int main(){return Rook::run();}
