#include "inventory.hpp"
// Group by the first White arrival (turn, figure, target). All
// possible intervening White moves are tested on the full board.
// A departure with no replacement after White turn 4 or 5 gives
// exactly the empty upper setup of middle.cpp or late.cpp, with
// only five landings left. We never use that shortcut on turn 3.
namespace Groups{
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
struct Group {
 int j0,t0,k0;
 long counts[6][2][32][6]={},first=0,waitsCount=0,exits[6]={};
 bool failed=false;
 bool move(Board&q,int j){
   M m=plan.at(j);
   if(!q.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))return false;
   q=q.moved(0,m);
   return !q.checked(0)&&q.ep<0;
 }
 void scan(const Board&p,int j=0){
  p.each<0>(1,[&](M m){
    auto q=p.moved(1,m);
    if(q.checked(1))return false;
    if(j<j0){
      if(m.b>=32){if(!move(q,j))abort();scan(q,j+1);}
    }else if(j==j0){
      if(m.b==t0&&m.u==k0){
        ++first;
        if((p.side[0]&bit(m.b))||!move(q,j))failed=true;
        else scan(q,j+1);
      }
    }else if(m.b<32)++counts[j][m.a!=t0][m.b][m.u];
    else if(m.a==t0){if(j<3||!move(q,j))failed=true;++exits[j];}
    else if(j<4){if(!move(q,j))failed=true;else scan(q,j+1);}
    else ++waitsCount;
    return false;
  });
 }
 bool run(){
   scan(start);
   if(failed||!first)return false;
   Home b(start);
   long fast=0;
   for(int j=1;j<=4;j++){
    b=b.go(plan[j-1].a,plan[j-1].b);
    if(j<=j0)continue;
    if(b.at(t0)>=0)return false;
    if(j==4 && waitsCount){
      bool seen=false;
      inbound(b,{},t0,[&](Foe w){seen|=w.k==k0;return true;});
      if(!seen||!Extend::block(b,6,2,t0))return false;
    }
    for(int k=0;k<2;k++){
     for(int t=0;t<32;t++){
      for(int x=0;x<6;x++)if(counts[j][k][t][x]){
        fast+=counts[j][k][t][x];
        Foe a(t,x),f=k?Foe(t0,k0):Foe{};
        auto h=b.remove(t);
        if(Extend::respond(h,a,f,4,2-!!(b.o&bit(t))))continue;
        auto v=Reserves::White{}.add(a,true);
        if(k)v=v.add(f,true);
        v.quota-=!!(bit(t)&b.o);
        if(!v.answer(h,4,true))return false;
      }
     }
    }
   }
   if(core!=0xffffffff)abort();
   cout<<j0+1<<" "<<"PNBRQK"[k0]<<char('a'+t0%8)<<char('8'-t0/8)<<" "<<first<<" "<<fast<<" "<<waitsCount<<" "<<exits[3]<<" "<<exits[4]<<" PASS"<<endl;
   return true;
 }
};
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 init();
 int turn=atoi(argv[1]);
 string name(argv[2]),pieces="PNBRQK";
 if(turn<2||turn>3||name.size()!=3||name[1]<'a'||name[1]>'h'||name[2]<'5'||name[2]>'8')return 2;
 auto k=pieces.find(name[0]);if(k==string::npos)return 2;
 Groups::Group g{turn-1,(8-(name[2]-'0'))*8+name[1]-'a',int(k)};
 return !g.run();
}
