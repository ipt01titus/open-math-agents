#define LATE_OMITTED
#include "arrive.hpp"

// Exceptions to h5gate.cpp. Follow every exact history with 5.Bh5 or
// 5.Qh5 as first upper-half landing and 6.Nxe6 or 6.Rxe6. The rook
// never occurs. Play 6...Qxe6. On move seven certify every reply in
// the local model, optionally retaining a concrete move pair first.
namespace H5Concrete {
using namespace Arrive;
const vector<M> plan{{1,18,N,N},{11,19,P,P},{2,20,B,B},{6,21,N,N},{3,11,Q,Q}};
long first[6],pairs[6],replies,extra;
Board play(const Board&p,M m){
 if(!p.each<0>(0,[&](M x){return x.a==m.a&&x.b==m.b&&x.t==m.t&&x.u==m.u;}))abort();
 auto q=p.moved(0,m);
 if(q.checked(0)||q.ep>=0)abort();
 return q;
}

// No earlier promotion. Reset Black's captives to White's supply, retaining
// the pieces still on ranks 5-8 on the board. Any extra strength is White's.
bool local(const Board&p,int d,int n,bool more){
 White w;w.quota=n;
 U u=p.side[1]&half;
 while(u){
  int i=pop(u),k=0;
  while(!(p.pc[k]&bit(i)))++k;
  w=w.add({i,k},true);
 }
 if(w.answer(Home(p),d))return true;
 if(!more)return false;
 ++extra;
 return p.each<0>(0,[&](M z){
  if(z.b>=32)return false;
  auto v=p.moved(0,z);
  if(v.ep>=0||v.checked(0))return false;
  return !v.each<0>(1,[&](M m){
    auto r=v.moved(1,m);
    if(r.checked(1))return false;
    int a=!!(v.side[0]&bit(m.b));
    if(a>n)return false;
    if(m.t!=m.u)return true;
    return !local(r,d-(m.b<32),n-a,false);
  });
 });
}
void scan(const Board&p,int j=0){
 p.each<0>(1,[&](M m){
   auto q=p.moved(1,m);
   if(q.checked(1))return false;
   if(j<4){
     if(m.b>=32)scan(play(q,plan.at(j)),j+1);
   }else if(m.b==31){
     ++first[m.u];
     auto v=play(q,plan.at(4));
     if(m.u!=B&&m.u!=Q)return false;
     v.each<0>(1,[&](M z){
       if(z.b!=20||(z.u!=N&&z.u!=R))return false;
       auto r=v.moved(1,z);
       if(r.checked(1))return false;
       if(z.u==R||!(v.side[0]&bit(20)))abort();
       ++pairs[m.u];
       auto s=play(r,{11,20,Q,Q});
       if(s.each<0>(1,[&](M y){
          auto a=s.moved(1,y);
          if(a.checked(1))return false;
          if(y.t!=y.u)abort();
          ++replies;
          return !local(a,4-(y.b<32),2-!!(s.side[0]&bit(y.b)),true);
       }))exit(1);
       return false;
     });
   }
   return false;
 });
}
int run(){
 init();scan(start);
 if(core!=half||first[P]!=33415||first[N]!=2164||first[B]!=3833||
    first[R]!=42||first[Q]!=50281||first[K]||pairs[B]!=28||pairs[Q]!=1012)return 1;
 cout<<"5.Bh5 "<<first[B]<<", 5.Qh5 "<<first[Q]<<", 6.Rxe6 0, 6.Nxe6 "<<pairs[B]<<"+"<<pairs[Q]<<", Qxe6, replies "<<replies<<", extra pairs requested "<<extra<<", PASS"<<endl;
 return 0;
}
}
int main(){return H5Concrete::run();}
