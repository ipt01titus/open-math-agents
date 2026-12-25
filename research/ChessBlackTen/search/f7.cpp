#include "alert3.hpp"
// 4.Rxf7 or 4.Qxf7+ with Bxf7. After an exterior move play ...Nf6,
// after another ...e6. Handle intervening landings immediately.
namespace Rook {
int k;
constexpr int limit=6;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{20,13,B,B},{6,21,N,N},{12,20,P,P},{3,11,Q,Q}};
long counts[7][32][6],first,waitsCount[7];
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
     if(m.b==13&&m.t==k){++first;scan(play(q,plan.at(j)),j+1);}
   }else if(m.b<32)++counts[j][m.b][m.u];
   else{
     auto r=play(q,plan.at(j));
     ++waitsCount[j];
     if(j+1<limit)scan(r,j+1);
   }
   return false;
 });
}
int run(){
 init();
 scan(start);
 Home b(start);
 for(int j=0;j<4;j++)b=b.go(plan[j].a,plan[j].b);
 auto w=Reserves::White{}.add(Foe(13,k),true).drop(0);
 w.quota=2;
 if(k==R?(counts[4][24][P]!=1||counts[4][31][P]!=1):(counts[4][13][B]!=4||counts[5][21][N]!=3))return 1;
 int miss=0;long fast[7]={};
 for(int j=4;j<limit;j++){
   for(int t=0;t<32;t++){
     for(int x=0;x<6;x++)if(counts[j][t][x]){
       fast[j]+=counts[j][t][x];
       if(Extend::block(b,5,2,t))continue;
       auto v=w.add(Foe(t,x),true);
       v.quota-=!!(bit(t)&b.o);
       // Four classes are verified from the full board by specific.cpp.
       if(j==4&&k==R&&x==P&&(t==24||t==31))continue;
       if(j==4&&k==Q&&t==13&&x==B)continue;
       if(j==5&&k==Q&&t==21&&x==N)continue;
       if(!v.answer(b.remove(t),4)){
         cerr<<"Missing "<<j<<" "<<t<<" "<<x<<" "<<counts[j][t][x]<<endl;
         miss++;
       }
     }
   }
   b=b.go(plan[j].a,plan[j].b);
 }
 if(first!=(k==Q?121:2)||!w.hold(b,5)||core!=0xffffffff){cerr<<"hold failure"<<endl;return 1;}
 if(miss)return 1;
 cout<<"4."<<(k==Q?'Q':'R')<<"xf7 Bxf7 "<<first;
 for(int j=4;j<limit;j++)cout<<" | "<<fast[j]<<" "<<waitsCount[j];
 cout<<" PASS"<<endl;
 return 0;
}
}
int main(int argc,char**argv){
 if(argc!=2||(string(argv[1])!="Q"&&string(argv[1])!="R"))return 2;
 Rook::k=*argv[1]=='Q'?Q:R;
 return Rook::run();
}
