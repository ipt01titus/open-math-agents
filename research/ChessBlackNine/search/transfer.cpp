#include "inventory.hpp"
namespace Prior {
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
long counts[6][6][32][6],first[6],waitsCount,exits[6];
int t0,required,kind; decltype(counts) already;
Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}
// A withdrawal on turn three can be followed by one more exact White
// move before handoff. No occupant remains after this withdrawal.
void withdrawal(const Board&p){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(m.b<32)++counts[3][K][m.b][m.u];
   else {play(q,plan.at(3));++exits[3];}
   return false;
 });
}
void scan(const Board&p,int j=0,int piece=-1){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(piece==-1){
     if(m.b>=32){
       if(j<2)scan(play(q,plan.at(j)),j+1);
     }else if(m.b==t0&&j==required&&m.u==kind){
       if(m.u==K||j==0)abort();
       ++first[j];
       scan(play(q,plan.at(j)),j+1,m.u);
     }
   }else if(m.b<32)++counts[j][m.a==t0?K:piece][m.b][m.u];
   else if(m.a==t0){
     auto r=play(q,plan.at(j));
     ++exits[j];
     if(j==2)withdrawal(r);
   }else if(j<4)scan(play(q,plan.at(j)),j+1,piece);
   else ++waitsCount;
   return false;
 });
}
int run(){
 init();
 required=2;scan(start);
 std::memcpy(already,counts,sizeof(counts));
 std::memset(counts,0,sizeof(counts));
 std::memset(exits,0,sizeof(exits));
 waitsCount=0;
 required=1;scan(start);
 Home b(start);
 long fast=0,gap=0;
 for(int j=1;j<=4;j++){
   b=b.go(plan[j-1].a,plan[j-1].b);
   if(j<=1)continue;
   if(j==4&&!Extend::block(b,6,2,t0)){cerr<<"stationary failure "<<j<<endl;++gap;}
   if(j>=3&&exits[j]&&!Extend::hold(b.go(plan[j].a,plan[j].b),5,2)){cerr<<"exit failure "<<j<<endl;++gap;}
   for(int k=K;k>=0;k--){
     for(int t=0;t<32;t++){
       for(int x=0;x<6;x++)if(counts[j][k][t][x]){
         fast+=counts[j][k][t][x];
         if(already[j][k][t][x])continue;
         // Delegated third moves are verified from the initial position
         // by recapture.cpp and centre.cpp with their actual histories.
         if(j==2){
           if(k==K&&x==kind&&((kind==N&&t0==28&&(t==11||t==22))
            ||(kind==P&&t0==30&&t==22)||(kind==Q&&t0==31&&t==13)))continue;
           if((k==P&&t0==28&&x==Q&&t==31)||(k==Q&&t0==31&&x==P&&t==28))continue;
         }
         Foe a(t,x),f=k==K?Foe{}:Foe(t0,k);
         auto h=b.remove(t);
         if(Extend::respond(h,a,f,4,2-!!(b.o&bit(t))))continue;
         auto v=Reserves::White{}.add(a,true);
         if(k!=K)v=v.add(f,true);
         v.quota-=!!(bit(t)&b.o);
         cerr<<"Material "<<j<<" "<<k<<" "<<t<<" "<<x<<" "<<counts[j][k][t][x]<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
         if(!v.answer(h,4,true)){
           cerr<<"Missing "<<j<<" "<<k<<" "<<t<<" "<<x<<" "<<counts[j][k][t][x]<<endl;
           gap+=counts[j][k][t][x];
         }
       }
     }
   }
   cerr<<"j "<<j<<" seconds "<<(double)clock()/CLOCKS_PER_SEC<<endl;
 }
 if(core!=0xffffffff||gap||!first[1]||!first[2])return 1;
 cout<<"PNBRQK"[kind]<<char('a'+t0%8)<<char('8'-t0/8)<<". First on turn 2: "<<first[1]<<", on turn 3: "<<first[2]<<", second "<<fast<<", waits "<<waitsCount<<", exits "<<exits[2]<<" "<<exits[3]<<" "<<exits[4]<<", PASS"<<endl;
 return 0;
}
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 string goal=argv[1];
 if(goal!="Qh5"&&goal!="Ng5"&&goal!="Ne5"&&goal!="Pe5"&&goal!="Pg5")return 2;
 Prior::t0=goal[1]-'a'+24; Prior::kind=goal[0]=='N'?N:goal[0]=='Q'?Q:P;
 return Prior::run();
}
