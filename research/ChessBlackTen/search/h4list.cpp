#define LATE_OMITTED
#include "arrive.hpp"
// 4th-turn first landing on h5. Black develops ...Nf6.
// Separate next moves according to departure, stay, relocation and arrival.
namespace H5 {
vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N}};
long counts[6][32][6],first,waitsCount,exits;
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
   }else if(m.b==31){
     ++first;
     auto v=play(q,plan.at(3));
     v.each<0>(1,[&](M z){
       auto r=v.moved(1,z);
       if(r.checked(1))return false;
       if(z.b<32)++counts[z.a==31?K:m.u][z.b][z.u];
       else if(z.a==31){play(r,{3,11,Q,Q});++exits;}
       else ++waitsCount;
       return false;
     });
     if(m.u==K)abort();
   }
   return false;
 });
}
int run(int argc,char**argv){
 init();
 scan(start);
 Home b(start);
 for(M m:plan)b=b.go(m.a,m.b);
 if(!b.safe()){
  cerr<<"wait failure"<<endl;return 1;
 }
 for(int i=1;i<argc;i++){
   int t=atoi(argv[i]);
   if(t<8||t>=31)return 2;
   long fast=0,gap=0;
   cerr<<"Target "<<t<<" @"<<(double)clock()/CLOCKS_PER_SEC<<endl;
   // K marks departure from h5. The first occupant cannot be a king.
   for(int k=K;k>=0;k--){
     for(int x=0;x<6;x++)if(counts[k][t][x]){
       fast+=counts[k][t][x];
       Foe a(t,x),f=k==K?Foe{}:Foe(31,k);
       auto h=b.remove(t);
       auto v=Reserves::White{}.add(a,true);
       if(k!=K)v=v.add(f,true);
       v.quota-=!!(bit(t)&b.o);
       if(!v.answer(h,4,true)){
         cerr<<"Missing "<<k<<" "<<t<<" "<<x<<" "<<counts[k][t][x]<<endl;
         gap+=counts[k][t][x];
       }
     }
   }
   if(core!=0xffffffff||first!=3283||gap||!fast)return 1;
   cout<<"4.h5 Nf6, immediate target "<<t<<" second "<<fast<<" PASS"<<endl;
 }
 return 0;
}
}
int main(int argc,char**argv){return H5::run(argc,argv);}
