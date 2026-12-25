#include "inventory.hpp"
// A first capture on e6 or Qxf7 on turn four. Answer ...fxe6 or ...Bxf7.
// If White waits, ...Nf6 precedes a local proof of all five further landings.
// Otherwise enumerate every actual intervening landing.
namespace Extra {
int from, target;
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B}};
long counts[6][32][6],first[6],waitsCount[6];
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
   }else if(m.b==target){
     ++first[m.u];
     if(target==13&&m.u==R)return false;
     auto v=play(q,{from,target,from==13?P:B,from==13?P:B});
     v.each<0>(1,[&](M z){
       auto r=v.moved(1,z);
       if(r.checked(1))return false;
       if(z.b<32)++counts[m.u][z.b][z.u];
       else {play(r,{6,21,N,N});++waitsCount[m.u];}
       return false;
     });
   }
   return false;
 });
}
int run(){
 init();
 scan(start);
 Home b(start);
 for(M m:plan)b=b.go(m.a,m.b);
 if(b.at(20)!=B||b.at(13)!=P||!(b.from(target)&bit(from)))return 1;
 b=b.go(from,target);
 long total=0,passed=0;
 for(int k=0;k<6;k++)if(first[k]){
   if(k==P||k==K)return 1;
   if(target==13&&k==R){total+=first[k]; continue;}
   auto w=Reserves::White{}.add(Foe(target,k),true).drop(0);
   w.quota=1;
   if(!(b.quiet(6)&bit(21)))return 1;
   bool ok=w.hold(b.go(6,21),5);
   long fast=0;
   for(int t=0;t<32;t++){
     if(t==4)continue;
     bool covered=Extend::block(b,5,1,t);
     for(int x=0;x<6;x++)if(counts[k][t][x]){
       fast+=counts[k][t][x];
       if(covered)continue;
       auto v=w.add(Foe(t,x),true);
       v.quota-=!!(bit(t)&b.o);
       if(!v.answer(b.remove(t),4)){
         cerr<<"Missing "<<k<<" "<<t<<" "<<x<<" "<<counts[k][t][x]<<endl;
         ok=false;
       }
     }
   }
   if(core!=0xffffffff)return 1;
   total+=first[k];
   if(ok)passed+=first[k];
   cout<<"4."<<"PNBRQK"[k]<<(target==20?"xe6 fxe6":"xf7 Bxf7")<<". First "<<first[k]<<", second "<<fast<<", waits "<<waitsCount[k]<<", "<<(ok?"PASS":"GAP")<<endl;
 }
 return total!=(target==20?471:123)||passed!=(target==20?471:121);
}
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 string goal=argv[1];
 if(goal!="e6"&&goal!="f7")return 2;
 Extra::target=goal=="e6"?20:13;
 Extra::from=33-Extra::target;
 return Extra::run();
}
