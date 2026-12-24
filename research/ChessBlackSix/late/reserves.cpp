#include "reserves.hpp"
using namespace Reserves;

[[noreturn]] void fail(const char* msg){cerr<<msg<<"\n";exit(1);}
void require(bool ok,const char* msg){if(!ok)fail(msg);}

Home setup(){
 Home b(start);
 for(auto [i,t]:vector<pair<int,int>>{{1,18},{11,19},{2,20},{6,21},{3,11}}){
   require(b.safe()&&(b.quiet(i)&bit(t)),"invalid setup");
   b=b.go(i,t);
 }
 require(b.safe()&&(b.quiet(0)&bit(2)),"rook cannot reach c8");
 Home c=b.go(0,2);
 require(c.safe()&&(c.quiet(2)&bit(0)),"rook cannot return to a8");
 return b;
}

int main(){
 init();
 Home stage=setup();
 for(int rook:{0,2}){
   Home b=rook==0?stage:stage.go(0,2);
   int mask=0;
   require(White{}.inbound(b,9,[&](const White&v,int t,bool promotion){
     int k=v.a[0].k;
     if(promotion||(k!=R&&k!=Q))return false;
     mask|=1<<k;
     Home p=b.remove(t);
     if(!(p.quiet(rook,v.o)&bit(3)))return false;
     Home u=p.go(rook,3);
     if(!(u.quiet(3,v.o)&bit(2)))return false;
     Home r=u.go(3,2);
     if(!(r.quiet(2,v.o)&bit(3)))return false;
     if(!v.phase(u,4)||!v.phase(r,4))return false;
     cout<<"rook "<<"ac"[rook/2]<<"8  "<<"PNBRQK"[k]<<"xb7 Rd8  d8-c8-d8  OK"<<endl;
     return true;
   }),"b7 failed");
   require(mask==((1<<Q)|(1<<R)),"wrong b7 arrivals");

   int captures=2,h5=0;
   for(int t=0;t<32;t++){
     if(t==9||t==4||(!(b.o&bit(t))&&t!=31))continue;
     require(White{}.inbound(b,t,[&](const White&v,int x,bool promotion){
       int k=v.a[0].k;
       if(promotion)return false;
       if(t==31&&k!=B&&k!=Q)return true;
       if(k==P)return false;
       bool need=t==20&&(k==R||(k==N&&rook==2));
       if(!v.answer(b.remove(x),4,need))return false;
       if(x==31)++h5;else ++captures;
       cout<<"rook "<<"ac"[rook/2]<<"8  "<<"PNBRQK"[k]<<(t==31?"":"x")
           <<char('a'+t%8)<<char('8'-t/8)<<(need?"  <=3/4":"")<<"  OK"<<endl;
       return true;
     }),"extra case failed");
   }
   require(captures==26&&h5==2,"wrong arrival count");
   for(int t:{30,28,23}){
     require(!(b.o&bit(t))&&(jump[t]&~core),"invalid knight arrival");
     White w=White{}.add(Foe(t,N),true);
     if(t==30){
       int to=rook==0?1:0;
       require((b.quiet(rook,w.o)&bit(to))&&w.keep(b.go(rook,to),4),"Ng5 failed");
     }else{
       int from=t==28?18:14;
       require((b.from(t)&bit(from))&&w.drop(0).hold(b.go(from,t),4),"knight capture failed");
     }
     cout<<"rook "<<"ac"[rook/2]<<"8  N"<<char('a'+t%8)<<char('8'-t/8)<<" "
         <<(t==30?(rook==0?"Rb8":"Ra8"):t==28?"Nc6xe5":"g7xh6")<<"  OK"<<endl;
   }
 }
 require(core==half,"core restoration failed");
 cout<<"Verified both phases, all 26 capture pairs and 5 quiet pairs per phase. Three marked cases require at most 3 captures in the first 4 landings."<<endl;
}
