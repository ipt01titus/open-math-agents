#include "inventory.hpp"
// A first non-capture on b6 or g6. Take it immediately.
// If White waits, ...Nf6 yields the turn-five recapture structure.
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
     auto v=play(q,{from,target,P,P});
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
 if(b.at(target)!=-1||b.at(from)!=P||!(b.from(target)&bit(from)))return 1;
 b=b.go(from,target);
 long total=0,passed=0;
 for(int k=0;k<6;k++)if(first[k]){
   if(k==P||k==K)return 1;
   auto w=Reserves::White{}.add(Foe(target,k),true).drop(0);
   w.quota=2;
   bool ok=Extend::hold(b.go(6,21),5,2);
   long fast=0;
   for(int t=0;t<32;t++){
     if(t==4)continue;
     bool covered=Extend::block(b,5,2,t);
     for(int x=0;x<6;x++)if(counts[k][t][x]){
       fast+=counts[k][t][x];
       if(covered)continue;
       auto v=w.add(Foe(t,x),true);
       v.quota-=!!(bit(t)&b.o);
       if(!Extend::respond(b.remove(t),Foe(t,x),{},4,v.quota)&&!v.answer(b.remove(t),4)){
         cerr<<"Missing "<<k<<" "<<t<<" "<<x<<" "<<counts[k][t][x]<<endl;
         ok=false;
       }
     }
   }
   if(core!=0xffffffff)return 1;
   total+=first[k];
   if(ok)passed+=first[k];
   cout<<"4."<<"PNBRQK"[k]<<(target==17?"b6 axb6":"g6 hxg6")<<". First "<<first[k]<<", second "<<fast<<", waits "<<waitsCount[k]<<", "<<(ok?"PASS":"GAP")<<endl;
 }
 return total!=(target==17?278:461)||passed!=total;
}
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 string goal=argv[1];
 if(goal!="b6"&&goal!="g6")return 2;
 Extra::target=goal=="b6"?17:22;
 Extra::from=goal=="b6"?8:15;
 return Extra::run();
}
